#!/usr/bin/env python3
"""Rational certificate for Appendix C and a finite determinant test.

The analytic calculation uses Taylor bounds of known sign. No floating
point decision is used. The finite test treats the polynomial matrix at
more than one positive Taylor order, with independent evaluation points.
"""
from fractions import Fraction as F
from itertools import accumulate
from random import Random
from check_additive import Field


def atan_unit(n, end):
    return sum(F((-1)**i, (2*i+1)*n**(2*i+1)) for i in range(end+1))


def check_gaussian():
    mu, lam = F(836424,10**6), F(285372,10**6)
    # Machin's formula and alternating bounds.
    pi_lo = 16*atan_unit(5,15) - 4*atan_unit(239,4)
    density = F(398942280401433,10**15)
    assert 2*pi_lo*density**2 > 1
    # h(t) = E (G-t)_+ for a standard normal G.
    # t^2 integral_0^1 exp(-t^2 y^2/2) dy is nonnegative for either sign.
    def upper(t):
        z = t*t
        A,term = 1+z,F(1)
        for i in range(1,181):
            term *= -z/(2*i)
            A += term*(1+z/(2*i+1))
        # An even degree Taylor polynomial upper-bounds exp(-x), x>=0.
        assert A>0
        return density*A-t/2
    finite = mu/2-lam+sum(upper(mu*a-lam) for a in range(11))
    # For a>=11 the thresholds exceed 8. The normal excess is at most
    # exp(-t^2/2), whose successive values have ratio below 1/2.
    assert 11*mu-lam>8 and 8*mu>1
    partial,term = F(1),F(1)
    for i in range(1,81):
        term *= F(32,i)
        partial += term
    assert 2/partial < F(3,10**14)
    total = finite+2/partial
    assert total < F(915679012,10**9)
    assert F(91568,10**5)**2 < F(839,1000)
    print(f'  Gaussian bound with mu={mu}, lambda={lam}: '
          f'upper estimate {float(total):.12f} < 0.915679012')


def finite_test():
    # Construct polynomial entries in the monomial basis over F_8.
    # The order-a operator is a sum of c[a,j](T) D_j. For a>0 its
    # coefficients have degree at most 2 wt(j) and c[a,j](1)=[a=j].
    f = Field(0b1011)
    q = f.q
    rng = Random(820654)
    L = list(accumulate(sorted(x.bit_count() for x in range(q)),initial=0))

    def add_scaled(out,P,v):
        if v:
            for i,c in P.items():
                out[i] = out.get(i,0)^f.mul(c,v)

    def mul_add(out,P,Q):
        for i,x in P.items():
            if x:
                for j,y in Q.items():
                    if y:
                        out[i+j] = out.get(i+j,0)^f.mul(x,y)

    def det(A):
        d = {0:{0:1}}
        unreduced = {0:0}
        for row in A:
            e = {}
            ub = {}
            for mask,pol in d.items():
                for k,entry in enumerate(row):
                    if mask>>k&1 or not any(entry.values()):
                        continue
                    nxt = mask|1<<k
                    mul_add(e.setdefault(nxt,{}),pol,entry)
                    v = unreduced[mask]+max(j for j,z in entry.items() if z)
                    ub[nxt] = max(ub.get(nxt,0),v)
            d,unreduced = e,ub
        D = (1<<q)-1
        return max((j for j,z in d.get(D,{}).items() if z),default=-1),unreduced.get(D,-1)

    nonzero = strict = tight = 0
    trials = 120
    for it in range(trials):
        orders = rng.choice([(4,2,2),(4,3,1),(3,3,2),(5,1,1,1),(4,1,1,1,1)])
        # The best q distinct (order,output) pairs using these counts.
        bound = f.u*q-2*sum(L[h] for h in orders)
        A = []
        for a,n in enumerate(orders):
            C = [{0:int(a==0)}]
            for j in range(1,q):
                p = {d:rng.randrange(q) for d in range(1,2*j.bit_count()+1)} if a else {}
                p[0] = f.sum(p.values())^int(a==j)
                assert f.sum(p.values())==int(a==j)
                C.append(p)
            for x in rng.sample(range(q),n):
                row = []
                for k in range(q):
                    e = {}
                    for j in range(k+1):
                        if j&k==j:
                            add_scaled(e,C[j],f.power(x,k-j))
                    assert f.sum(e.values())==(f.power(x,k-a) if a&k==a else 0)
                    row.append(e)
                A.append(row)
        degree,raw = det(A)
        assert degree<=bound
        strict += raw>bound and degree>=0
        nonzero += degree>=0
        tight += degree==bound
    assert strict and nonzero
    print(f'  Joint order test: {trials} determinants over F_8, {nonzero} nonzero, '
          f'{strict} with cancellations needed, {tight} attaining the bound.')


if __name__=='__main__':
    check_gaussian()
    finite_test()
    print('All leading constant checks passed.')

