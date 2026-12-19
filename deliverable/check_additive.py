#!/usr/bin/env python3
"""Exact certificates for the additive construction. Python 3.10+.

The first-order approximations use unions of punctured subfield lines.
We build them explicitly, compute every residual rank by finite field
elimination, and bound all logarithms by rational intervals. At small
sizes we independently form full matrices of translations on points.
"""
from fractions import Fraction as F
from check_binary import BinaryField
from check_bounds import log_interval


class Field(BinaryField):
    def __init__(self,modulus):
        super().__init__(modulus)
        self.u = self.q.bit_length()-1

    def mul(self,a,b):
        return self.powers[self.log[a]+self.log[b]] if a and b else 0

    def power(self,a,k):
        if a:
            return self.powers[(self.log[a]*k)%self.n]
        if not k:
            return 1
        assert k>0
        return 0

    def sum(self,items):
        v = 0
        for x in items:
            v ^= x
        return v

    def product(self,items):
        v = 1
        for x in items:
            v = self.mul(v,x)
        return v

    def lagrange(self,points,target):
        """Weights at target for the Lagrange polynomials on distinct nodes."""
        assert len(set(points))==len(points)
        out = []
        for a in points:
            other = [b for b in points if b!=a]
            num = self.product(b ^ target for b in other)
            den = self.product(b ^ a for b in other)
            out.append(self.mul(num,self.power(den,-1)))
        return out

    def rank(self,rows):
        """Gaussian elimination with sparse normalized pivots in log tables."""
        basis = {}
        L,exp,n = self.log,self.powers,self.n
        for source in rows:
            row = list(source)
            for i,value in enumerate(row):
                if not value:
                    continue
                w = L[value]
                if i not in basis:
                    basis[i] = [(k,(L[a]-w)%n) for k,a in enumerate(row) if a]
                    break
                for k,e in basis[i]:
                    row[k] ^= exp[w+e]
        return len(basis)


def approximation(field,h):
    """Use 2^h+1 lines with directions 1,g,...,g^(2^h)."""
    f = field
    n = 1<<(f.u//2)
    assert n*n==f.q
    lines = (1<<h)+1
    assert lines<=n+1
    z = [f.powers[i*(n-1)] for i in range(lines)]
    roots = [f.power(a,pow(2,-h,n+1)) for a in z]
    weights = f.lagrange(roots,0)
    moments = [f.sum(f.mul(w,f.power(a,e)) for w,a in zip(weights,z))
               for e in range(n+2)]
    assert moments[0]==1
    assert all(moments[j*pow(2,-h,n+1)%(n+1)]==0 for j in range(1,lines))
    # Translation by y with coefficient w_i / y on each subfield line.
    stencil = {f.powers[i+(n+1)*v]:f.mul(w,f.powers[f.n-(i+(n+1)*v)])
               for i,w in enumerate(weights) for v in range(n-1)}
    assert len(stencil)==lines*(n-1) and all(stencil.values())
    # Full residual E = D_1 - S. D_{n*a+n-a} has coefficient moments[a+1].
    coeff = [moments[a+1] for a in range(n)]
    assert not coeff[0]
    return stencil,coeff


def block_ranks(f,C):
    """Matrix for each input total m, output total m-n.

    Columns (a,b) represent X^(na+b), rows (t,m-n-t).
    Lucas' identity in characteristic 2 is the subset test.
    A transpose has the same rank.
    """
    n = len(C)
    ranks = []
    for m in range(n,2*n-1):
        def rows():
            for a in range(m-n+1,n):
                b = m-a
                yield [C[a-t] if t&a==t and (m-n-t)&b==m-n-t else 0
                       for t in range(m-n+1)]
        ranks.append(f.rank(rows()))
    return ranks


def cross_check(f,stencil,C,rank):
    """Direct evaluation-basis computation, independent of the rank blocks."""
    q,n = f.q,len(C)
    # All moments. Directly check every coefficient of the error stencil.
    for j in range(q):
        res = int(j==1)^f.sum(f.mul(c,f.power(v,j)) for v,c in stencil.items())
        a,r = divmod(j-n,n-1)
        expected = C[a] if r==0 and 0<=a<n else 0
        assert res==expected,(q,j,res,expected)
    # On the full additive field grid, D1 at x has weight 1/y at x+y.
    # Build the actual q by q matrix, including the diagonal and zero.
    row = [0]+[f.power(v,-1)^stencil.get(v,0) for v in range(1,q)]
    assert f.sum(row)==0
    actual = f.rank([row[x^y] for y in range(q)] for x in range(q))
    assert actual==rank,(actual,rank)


def rank_profile(modulus,levels,all_rows=False):
    f = Field(modulus)
    n = 1<<(f.u//2)
    result = []
    last = set()
    for h in levels:
        stencil,C = approximation(f,h)
        assert last<set(stencil)
        last = set(stencil)
        r = sum(block_ranks(f,C))
        assert 0<r<f.q
        if all_rows or f.q<=256:
            cross_check(f,stencil,C,r)
        result.append(r)
    return result


def costs(q,labels,levels,ranks):
    """Return bin counts, probabilities per offset, and the entropy interval."""
    n = 1<<((q.bit_length()-1)//2)
    moves = F(q-1,2*labels)
    tail = [1,moves]+[F(r,q) for r in ranks]+[0]
    bins = [a-b for a,b in zip(tail,tail[1:])]
    cumulative = [0,1]+[1+((1<<h)+1)*(n-1) for h in levels]+[q]
    sizes = [b-a for a,b in zip(cumulative,cumulative[1:])]
    assert len(sizes)==len(bins)
    p = [v/s for s,v in zip(sizes,bins)]
    assert min(p)>0 and all(a>=b for a,b in zip(p,p[1:]))
    assert p[1]**2<=p[0]*p[-1]  # a dense move costs at most two base moves
    assert sum(sizes)==q and sum(bins)==1
    intervals = [log_interval(1/x) for x in p]
    bounds = [sum(w*y for w,y in zip(bins,col)) for col in zip(*intervals)]
    l,h = log_interval(q)
    return sizes,p,bounds[0]/h,bounds[1]/l


# (primitive polynomial, direction-level indices, certified error ranks,
#  tuple of (physical servers, strict exponent bound))
CASES = [
    (0x43, [0,1,2], [16,10,6], [(64,'0.632333')]),
    (0x11d, [0,1,2,3], [64,42,28,14], [(256,'0.565462')]),
    (0x409, [0,1,2,3,4], [256,170,114,72,42], [(1024,'0.517238')]),
    (0x1053, [0,1,2,3,4,5], [1024,682,460,308,204,102],
     [(3870,'0.4999994'), (3900,'0.497371'), (4000,'0.488814'), (4096,'0.480886')]),
    (0x402b, [0,1,2,3,4,5,6], [4096,2730,1842,1246,840,532,306],
     [(16384,'0.452502')]),
    (0x1002d, [0,1,2,3,4,5], [16384,10922,7372,5000,3408,2296],
     [(65536,'0.430463')]),
]


def main():
    for mod,levels,expected,certs in CASES:
        q = 1<<(mod.bit_length()-1)
        ranks = rank_profile(mod,levels)
        print(f"q={q}, modulus={hex(mod)}, ranks={ranks}",flush=True)
        assert ranks==expected
        for s,bound in certs:
            size,p,lo,hi = costs(q,s-1,levels,ranks)
            assert 0<lo<=hi<F(bound) and hi-lo<F(1,10**25)
            print(f"  {s} servers, limiting exponent {float(hi):.12f} < {bound}")
    print("All additive certificates passed.")


if __name__=="__main__":
    main()

