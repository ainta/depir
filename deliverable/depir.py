#!/usr/bin/env python3
"""Reference implementation of the two-factor construction over a prime field.

One block only. This is a small-instance correctness oracle, not a deployment
library. Queries are generated with a caller-selected mask for reproducible
testing. A real client would use independent uniform masks. No external packages.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import product
from math import comb, gcd, prod
from check_bounds import is_prime, coefficient_table


def multiply(A, B, limit, p):
    out = [0]*limit
    for i,x in enumerate(A[:limit]):
        if x:
            for j,y in enumerate(B[:limit-i]):
                out[i+j] = (out[i+j]+x*y) % p
    return out


def eval_at(coeffs, t, p):
    y = 0
    for c in reversed(coeffs):
        y = (y*t+c) % p
    return y


def hermite_zero(jets, p):
    """h(0) from expansions h(t+Z) mod Z**len(jets[t])."""
    out = 0
    for t,values in jets.items():
        if not values:
            continue
        limit = len(values)
        w = [1]
        w_zero = 1
        for u,other in jets.items():
            if u == t:
                continue
            for _ in other:
                w = multiply(w, [(t-u)%p, 1], limit, p)
                w_zero = -u*w_zero % p
        # Truncated division by the unit w(Z).
        quotient = []
        for j,entry in enumerate(values):
            coeff = entry-sum(quotient[j-i]*w[i] for i in range(1,min(j+1,len(w))))
            quotient.append(coeff*pow(w[0],-1,p) % p)
        out = (out+w_zero*eval_at(quotient, -t, p)) % p
    return out


def invert(M, p):
    n = len(M)
    V = [row[:] + [int(i==j) for j in range(n)] for i,row in enumerate(M)]
    for c in range(n):
        r = next(j for j in range(c,n) if V[j][c])
        V[r],V[c] = V[c],V[r]
        z = pow(V[c][c], -1, p)
        V[c] = [(x*z)%p for x in V[c]]
        for i in range(n):
            if i != c:
                a = V[i][c]
                V[i] = [(x-a*y)%p for x,y in zip(V[i],V[c])]
    return [row[n:] for row in V]


class Block:
    def __init__(self, p, a, b, m, degree, exceptions):
        """The group has order N=a*b dividing p-1. Its grid is H^m."""
        N = a*b
        assert is_prime(p) and (p-1)%N == 0 and gcd(a,b)==1
        assert m >= 1 and degree >= 0 and exceptions >= 0
        self.N, self.p, self.m = N,p,m
        self.a, self.b, self.E = a,b,(p-1)//N
        self.D, self.B = degree,exceptions
        self.R = (self.E*self.D+2*m)//(p-1)
        self.g = next(g for g in range(2,p) if pow(g,N,p)==1 and
                      all(pow(g,N//k,p)!=1 for k in range(2,N+1) if N%k==0 and is_prime(k)))
        self.group = tuple(pow(self.g,i,p) for i in range(N))
        self.grid = tuple(product(self.group,repeat=m))
        self.lifts = coefficient_table(a,b)
        self.bad = {k for k,u in enumerate(self.lifts) if k!=u}
        self.exps = tuple(z for z in product(range(N),repeat=m)
                          if sum(z)<=degree and sum(k in self.bad for k in z)<=exceptions)
        self.rows = self.point_set(self.exps)
        self.targets = tuple(tuple(self.group[r] for r in row) for row in self.rows)
        self.root = {pow(v,self.E,p):v for v in range(1,p)}
        self.cost = {d: (0 if d==1 else 1 if pow(d,a,p)==1 or pow(d,b,p)==1 else 2)
                     for d in self.group}
        self.approx = self.transform([self.E*k % p for k in self.lifts])
        self.true1 = self.transform([self.E*k % p for k in range(N)])
        assert all(self.cost[d]<=1 or self.approx[d]==0 for d in self.group)
        assert len(self.targets)==len(set(self.targets))==len(self.exps)

    def transform(self, sequence):
        return {d: (pow(self.N,-1,self.p)*
                     sum(x*pow(d,-k,self.p) for k,x in enumerate(sequence)))%self.p
                for d in self.group}

    @staticmethod
    def sections(I):
        fibers = defaultdict(list)
        for z in I:
            fibers[z[1:]].append(z[0])
        for x in fibers.values():
            x.sort()
        return fibers

    def point_set(self,I):
        if I == ((),):
            return ((),)
        fibers = self.sections(I)
        return tuple((r,)+row for r in range(max(map(len,fibers.values())))
                     for row in self.point_set(tuple(tail for tail,ks in fibers.items() if len(ks)>r)))

    @lru_cache(None)
    def inverse_vdm(self,powers):
        M = [[pow(self.g,k*r,self.p) for k in powers] for r in range(len(powers))]
        return invert(M,self.p)

    def evaluate(self, coeffs, point):
        return sum(c*prod(pow(x,k,self.p) for x,k in zip(point,z)) for z,c in coeffs.items())%self.p

    def interpolate(self,I,values):
        """Recursive interpolation on a restricted grid. Small tests use naive sums."""
        if I == ((),):
            return {():values[()]}
        p = self.p
        fibers = self.sections(I)
        samples = defaultdict(list)
        solved = {}
        for r in range(max(map(len,fibers.values()))):
            unresolved = tuple(t for t,ks in fibers.items() if len(ks)>r)
            data = {}
            for row,y in values.items():
                if row[0] == r:
                    point = tuple(self.group[u] for u in row)
                    data[row[1:]] = (y-self.evaluate(solved,point))%p
            new = self.interpolate(unresolved, data)
            for tail,c in new.items():
                samples[tail].append(c)
                powers = tuple(fibers[tail])
                if r+1==len(powers):
                    for k,row in zip(powers,self.inverse_vdm(powers)):
                        solved[(k,)+tail] = sum(a*b for a,b in zip(row,samples[tail]))%p
        assert len(solved)==len(I)
        return solved

    def preprocess(self, data):
        assert len(data)==len(self.targets)
        coeffs = self.interpolate(self.exps, dict(zip(self.rows,data)))
        return {x:self.evaluate(coeffs,x) for x in self.grid}

    def query(self,index,mask):
        """Each server t receives only x_t. The client retains the mask."""
        assert len(mask)==self.m
        u = [self.root[y] for y in self.targets[index]]
        return {t:tuple((v+t*r)%self.p for v,r in zip(u,mask)) for t in range(1,self.p)}

    def addresses(self,x):
        """Enumerate exactly the permitted probes without scanning the database."""
        z = x.count(0)
        if 2*z>self.R:
            return
        # Prepay both charges on all zero coordinates. Each nonzero
        # coordinate then has a zero-cost option, so DFS is output-sensitive.
        sources = [tuple((pow(v,self.E,self.p)*d%self.p, self.cost[d]) for d in self.group)
                   if v else tuple((d,0) for d in self.group) for v in x]
        def visit(i,move_left,cost_left,head):
            if i==self.m:
                yield head
            else:
                for y,c in sources[i]:
                    moved = int(c>0)
                    if moved<=move_left and c<=cost_left:
                        yield from visit(i+1,move_left-moved,cost_left-c,head+(y,))
        # Uniform caps are R moves and R+B cost. At z>0 we actually need
        # only R-2z moves outside the zeros (gaining z over the uniform cap).
        yield from visit(0,self.R-2*z,self.R+self.B-2*z,())

    def answer(self,table,x):
        return [table[y] for y in self.addresses(x)]

    @lru_cache(None)
    def local_weights(self,x,y,j):
        """Coefficients of Z^j for the slope 1 at this coordinate.
        Return a pair (ordinary part, correction part)."""
        p,N,E = self.p,self.N,self.E
        if x==0:
            return ((pow(N,-1,p)*pow(y,-(j//E),p))%p
                    if j%E==0 and j//E<N else 0,0)
        d = y*pow(x,-E,p)%p
        if j==0:
            return int(d==1),0
        if j==1:
            return self.approx[d]*pow(x,-1,p)%p,(self.true1[d]-self.approx[d])*pow(x,-1,p)%p
        weight = sum(comb(E*k,j)*pow(d,-k,p) for k in range(N))
        return weight*pow(N,-1,p)*pow(x,-j,p)%p,0

    def address_weight(self,x,y,mask):
        """Product in two indeterminates for order and number of corrections."""
        limit = self.R-2*x.count(0)
        V = {(0,0):1}
        for v,u,r in zip(x,y,mask):
            W = defaultdict(int)
            for (order,bad),value in V.items():
                for j in range(limit-order+1):
                    for c,wt in enumerate(self.local_weights(v,u,j)):
                        if wt and bad+c<=self.B:
                            key = order+j,bad+c
                            W[key] = (W[key]+wt*value*pow(r,j,self.p))%self.p
            V = W
        out = [0]*(limit+1)
        for (order,_),value in V.items():
            out[order] = (out[order]+value)%self.p
        return out

    def reconstruct(self,queries,answers,mask):
        jets = {}
        for t,x in queries.items():
            jet = [0]*max(0,self.R+1-2*x.count(0))
            for y,value in zip(self.addresses(x),answers[t],strict=True):
                if value:
                    for j,u in enumerate(self.address_weight(x,y,mask)):
                        jet[j] = (jet[j]+value*u)%self.p
            jets[t] = jet
        assert sum(map(len,jets.values()))>self.E*self.D
        return hermite_zero(jets,self.p)
