#!/usr/bin/env python3
"""Exact checks of the many-factor lift and marked Newton expansion.

Small d makes the asymptotic clipping thresholds trivial. In addition to the
prescribed thresholds, use tighter public caps to exercise the corrections.
All calculations are in integers or prime fields. No external packages.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb, gcd, prod
from check_bounds import is_prime
from depir import hermite_zero


def choose(z, j):
    """The integral binomial coefficient, including negative upper arguments."""
    return comb(z,j) if z >= 0 else (-1)**j*comb(j-1-z,j)


class Counts:
    def __init__(self, moduli, caps=None):
        self.ni = moduli
        d = self.d = len(moduli)
        assert all(gcd(a,b)==1 for i,a in enumerate(moduli) for b in moduli[:i])
        self.N = prod(moduli)
        self.L = (d-1).bit_length()
        self.digits = tuple(product(*(range(n) for n in moduli)))
        self.W = [sum(x*(self.N//n) for x,n in zip(a,moduli)) for a in self.digits]
        self.k = [w % self.N for w in self.W]
        assert sorted(self.k) == list(range(self.N))
        self.words = [tuple(sum(((x<<j)//n)&1 for x,n in zip(a,moduli))
                            for j in range(1,self.L+1)) for a in self.digits]
        self.mu = tuple(Q(sum(col),self.N) for col in zip(*self.words))
        # Maximal nonnegative integer t <= mu-j*sqrt(d), or 0 if none.
        self.standard = tuple(max([0]+[t for t in range(d+1)
            if t <= mu and (mu-t)**2 >= j*j*d]) for j,mu in enumerate(self.mu,1))
        self.caps = caps or self.standard
        assert len(self.caps) == self.L
        self.order = [sorted(range(d+1),key=lambda a:(abs(a-mu),a)) for mu in self.mu]
        self.ordinal = [{k:i for i,k in enumerate(row)} for row in self.order]
        self.carry = [self.clipped(s) for s in self.words]
        self.lift = [w-self.N*c for w,c in zip(self.W,self.carry)]
        assert all(a >= k and (a-k)%self.N==0 for a,k in zip(self.lift,self.k))
        self.cost = [sum(self.local_cost(i,x) for i,x in enumerate(s)) for s in self.words]

    def clipped(self, s):
        return sum(min(x,t) << (self.L-i-1)
                   for i,(x,t) in enumerate(zip(s,self.caps))) >> self.L

    def local_cost(self, i, x):
        rank = self.ordinal[i][x]
        if self.caps == self.standard:
            return rank if (x-self.mu[i])**2 > (i+1)**2*self.d else 0
        # General test rule: zero on the constant initial segment.
        seen = {min(v,self.caps[i]) for v in self.order[i][:rank+1]}
        return 0 if len(seen)==1 else rank

    def basis(self, r, s):
        return prod(choose(x-min(row[:j]),j) if j else 1
                    for row,j,x in zip(self.order,r,s))

    def interpolate(self, value, p):
        """Coefficients of an integer-valued tensor Newton basis over F_p."""
        terms = {}
        for r in product(range(self.d+1),repeat=self.L):
            s = tuple(row[j] for row,j in zip(self.order,r))
            diagonal = self.basis(r,s)
            assert abs(diagonal)==1
            old = sum(t*self.basis(v,s) for v,t in terms.items())
            coefficient = ((value(s)-old)*diagonal) % p
            if coefficient:
                terms[r] = coefficient
        return terms

    def marked(self, E, J, p):
        """A[j,h] is an array over the digit tuples, in lexicographic order."""
        nodes = set(self.words)
        correction = []
        for b in range(J+1):
            T = self.interpolate(lambda s: choose(-E*self.N*self.clipped(s),b),p)
            values = {}
            for s in nodes:
                row = Counter()
                for v,a in T.items():
                    row[sum(v)] += a*self.basis(v,s)
                values[s] = {l:x%p for l,x in row.items() if x%p}
            correction.append(values)
        A = {}
        for j in range(J+1):
            for i,(w,s) in enumerate(zip(self.W,self.words)):
                row = Counter()
                for b in range(j+1):
                    for h,x in correction[b][s].items():
                        row[h] += choose(E*w,j-b)*x
                assert sum(row.values())%p == choose(E*self.lift[i],j)%p
                for h,x in row.items():
                    if x%p:
                        assert h <= self.cost[i]
                        if (j,h) not in A:
                            A[j,h] = [0]*self.N
                        A[j,h][i] = x%p
        return A


def tensor_map(values, sizes, apply):
    """Independent one-axis transformations in row-major order."""
    A = list(values)
    for t,n in enumerate(sizes):
        stride = prod(sizes[t+1:])
        block = stride*n
        for pos in range(0,len(A),block):
            for h in range(pos,pos+stride):
                A[h:h+block:stride] = apply(n,A[h:h+block:stride])
    return A


def differences(n, xs):
    """Anchored inclusion-exclusion components of the given function."""
    return [xs[0]]+[a-xs[0] for a in xs[1:]]


def certificate(counts, p, E, J, fourier=True):
    assert is_prime(p)
    A = counts.marked(E,J,p)
    weights = [sum(x!=0 for x in a) for a in counts.digits]
    if fourier:
        assert p-1 == E*counts.N
        g = next(x for x in range(2,p) if pow(x,counts.N,p)==1 and
                 all(pow(x,counts.N//v,p)!=1 for v in range(2,counts.N+1)
                     if counts.N%v==0 and is_prime(v)))
        tables = {n:[[pow(g,-(counts.N//n)*a*b,p) for a in range(n)]
                      for b in range(n)] for n in counts.ni}

        def dft(n,xs):
            return [sum(a*b for a,b in zip(row,xs))*pow(n,-1,p)%p for row in tables[n]]
    for (j,h),a in A.items():
        U = tensor_map(a,counts.ni,differences)
        assert all(x%p==0 or w<=j+h for x,w in zip(U,weights))
        if fourier:
            T = tensor_map(a,counts.ni,dft)
            assert all(x==0 or w<=j+h for x,w in zip(T,weights))
    print(f'd={counts.d}, N={counts.N}, p={p}, E={E}, caps={counts.caps}, '
          f'orders 0..{J}, {len(A)} nonzero marked parts, '
          f'{(J+1)*counts.N} exact multipliers',flush=True)
    return A


def retrieve(counts, p, E, J, A):
    """One actual small-block retrieval using the marked transform.

    Each node sends its permitted values. Responses are combined only through
    the public marker cap. This test also forces a missing node.
    """
    N=counts.N
    assert p-1==E*N
    g = next(x for x in range(2,p) if len({pow(x,k,p) for k in range(N)})==N
             and pow(x,N,p)==1)
    H = tuple(pow(g,k,p) for k in range(N))
    idx = {x:i for i,x in enumerate(H)}
    toll = [sum(f % n != 0 for n in counts.ni) for f in range(N)]
    # One coordinate, arbitrary table dimension. Encode a deterministic
    # coefficient vector on the permitted set.
    B = 1
    D = 2*N-1
    R = (E*D+counts.d)//(p-1)
    assert R<=J
    kept = [i for i in range(N) if counts.lift[i]<=D and counts.cost[i]<=B]
    assert kept
    c = {i:(13*i*i+7*i+4)%p for i in kept}
    table = {y:sum(c[i]*pow(y,counts.k[i],p) for i in kept)%p for y in H}
    inv_N=pow(N,-1,p)
    transforms = {}
    for j in range(R+1):
        vals = [sum(a[i] for (jj,h),a in A.items() if j==jj and h<=B)%p for i in range(N)]
        transforms[j] = [sum(v*pow(d,-k,p) for k,v in zip(counts.k,vals))*inv_N%p
                         for d in H]
        assert all(not v or w<=j+B for v,w in zip(transforms[j],toll))
    for u,r in [(7,p-7),(3,0),(19,17)]:
        jets = {}
        for t in range(1,p):
            x = (u+t*r)%p
            K = R+B
            if x==0:
                assert R<counts.d
                jets[t]=[]
                continue
            allowed = [d for d in H if toll[idx[d]]<=K]
            data = [table[pow(x,E,p)*d%p] for d in allowed]
            jet=[]
            for j in range(R+1):
                got = sum(transforms[j][idx[d]]*v for d,v in zip(allowed,data))
                got = got*pow(r,j,p)*pow(x,-j,p)%p
                expected = sum(c[i]*choose(E*counts.lift[i],j)*
                               pow(x,E*counts.lift[i]-j,p)*pow(r,j,p) for i in kept)%p
                assert got==expected
                jet.append(got)
            jets[t]=jet
        assert sum(map(len,jets.values()))>E*D
        assert hermite_zero(jets,p)==table[pow(u,E,p)]
    print(f'  Protocol with {len(kept)} symbols, {len(allowed)} of {N} positions '
          f'per active node, three complete masked retrievals verified.')


if __name__=='__main__':
    b=Counts((2,3,5,7))
    certificate(b,211,1,6)
    b=Counts((2,3,5,7),(2,2))
    cert=certificate(b,211,1,6)
    retrieve(b,211,1,6,cert)
    b=Counts((3,5,7),(2,2))
    certificate(b,211,2,6)
    b=Counts((2,3,5,7,11),(3,2,2))
    certificate(b,2311,1,4)
    # Test binomial interpolation above characteristic 2 even for many nodes.
    # This last check concerns only the integer series, not the grid.
    certificate(b,2,9,9,fourier=False)
    print('All lifted identities and support checks passed.')

