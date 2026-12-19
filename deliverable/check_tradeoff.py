#!/usr/bin/env python3
"""Rational certificates for smooth polynomial storage/work tradeoffs.

Compute pivot columns in increasing input degree, including the coupling
between the degree and rank penalties. Small logarithms use outward
rounding to dyadic intervals before the rational series test.
"""
from fractions import Fraction as F
from check_additive import Field, approximation, block_ranks
from check_bounds import log_interval


def pivots(f,h):
    """A degree-k input is a pivot iff it increases the residual rank."""
    _,C = approximation(f,h)
    n = len(C)
    bad = []
    # Equal values of m have disjoint output degree sets from other m.
    # Increasing a within each block also increases input degree.
    for m in range(n,2*n-1):
        rows = []
        for a in range(m-n+1,n):
            b = m-a
            rows.append([C[a-t] if t&a==t and (m-n-t)&b==m-n-t else 0
                         for t in range(m-n+1)])
            if f.rank(rows)>f.rank(rows[:-1]):
                bad.append(n*a+b)
    assert len(bad)==sum(block_ranks(f,C))
    return bad


def log_bracket(x):
    assert x>=1
    scale = 1<<84
    lower = (x*scale)//1
    return (log_interval(F(lower,scale))[0],
            log_interval(F(lower+1,scale))[1])


def certify(mod,levels,tilt,space,time):
    f = Field(mod)
    q = f.q
    z = 1-F(tilt)/q
    assert 0<z<1
    total = (1-z**q)/(1-z)
    # Store numerators over a common denominator to keep this fast.
    r,s = z.numerator,z.denominator
    weights = [r**i*s**(q-1-i) for i in range(q)]
    den = sum(weights)
    assert F(den,s**(q-1))==total
    degree = F(sum(i*w for i,w in enumerate(weights)),den)
    beta = [F(sum(weights[k] for k in pivots(f,h)),den) for h in levels]
    tail = [1,degree/(q-1)]+beta+[0]
    masses = [a-b for a,b in zip(tail,tail[1:])]
    n = 1<<(f.u//2)
    cumulative = [0,1]+[1+((1<<h)+1)*(n-1) for h in levels]+[q]
    sizes = [b-a for a,b in zip(cumulative,cumulative[1:])]
    p = [w/k for w,k in zip(masses,sizes)]
    assert sum(masses)==1 and min(p)>0
    assert all(a>=b for a,b in zip(p,p[1:]))
    assert p[1]**2<=p[0]*p[-1]
    # H(pi) = ln(total) + degree * ln(1/z).
    source_lo = log_bracket(total)[0]+degree*log_bracket(1/z)[0]
    work_hi = sum(w*log_bracket(1/x)[1] for w,x in zip(masses,p))
    storage = log_interval(q)[1]/source_lo
    work = work_hi/source_lo
    assert storage<F(space) and work<F(time)
    print(f"{q-1} servers, geometric ratio {z}, "
          f"space {float(storage):.10f} < {space}, work {float(work):.10f} < {time}")


if __name__=="__main__":
    for args in [
        (0x13,range(2),3,'1.149173','0.497779'),
        (0x43,range(3),2,'1.038967','0.484966'),
        (0x11d,range(4),1,'1.007414','0.493719'),
        (0x11d,range(4),2,'1.028314','0.429329'),
        (0x409,range(5),F(1,4),'1.000376','0.499933'),
        (0x409,range(5),1,'1.005906','0.449847'),
        (0x409,range(5),2,'1.022401','0.389127'),
    ]:
        certify(*args)
    print("All tilted inequalities verified with rational arithmetic.")

