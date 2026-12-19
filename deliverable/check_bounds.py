#!/usr/bin/env python3
"""Reproduce the exponent certificates in the paper using integers and rationals.
Run with ordinary Python 3. No packages, files or network access are required.
"""
from fractions import Fraction as F
from math import gcd, isqrt
from itertools import product


def is_prime(x):
    return x > 1 and all(x % u for u in range(2, isqrt(x) + 1))


def two_factor(a, b):
    """Return (shift, error count) for w = shift + b*i + a*j."""
    assert a >= 2 and b >= 2 and gcd(a, b) == 1
    N = a*b
    shift = (a+b-N-1)//2
    # Count, for each i, the j in [0,b) with w<0 or w>=N.
    count = 0
    for i in range(a):
        l = shift+b*i
        count += max(0, min(b, -(l//a)))
        count += max(0, min(b, b+(l-N)//a))
    return shift, count


def coefficient_table(a, b):
    N = a*b
    shift, count = two_factor(a,b)
    lifts = [None]*N
    for i,j in product(range(a),range(b)):
        w = shift + b*i + a*j
        assert lifts[w % N] is None
        lifts[w % N] = w
    assert sum(x != k for k,x in enumerate(lifts)) == count
    return lifts


def log_interval(x, k=32):
    """Certified endpoints for ln(x), x a positive rational >= 1, by atanh."""
    x = F(x)
    assert x >= 1
    def reduced(z):
        assert 1 <= z <= 2
        u = (z-1)/(z+1)
        partial = 2 * sum(u**(2*j+1)/(2*j+1) for j in range(k))
        tail = (2*u**(2*k+1))/((2*k+1)*(1-u*u))
        return partial, partial+tail
    e = x.numerator.bit_length()-x.denominator.bit_length()
    if x < 2**e:
        e -= 1
    assert e >= 0
    l0,u0 = reduced(F(2))
    l1,u1 = reduced(x/2**e)
    return e*l0+l1, e*u0+u1


def certificate(a, b, inv_t, inv_v, max_alpha, slack, *, verbose=True):
    q = a*b+1
    assert (q & (q-1)) == 0 or is_prime(q)
    N = q-1
    _, bad = two_factor(a,b)
    if N <= 2000000:
        coefficient_table(a,b)
    # Use dimensionless gamma, D = floor(((N-1)/2 + N*gamma)*m).
    # The same gamma is the slack fraction on the correction count.
    r = F(N+3,2*N)+slack
    beta = F(bad,N)+slack
    t,v = 1/F(inv_t), 1/F(inv_v)
    assert 0 < t <= 1 and 0 < v <= 1
    Z = 1+(a+b-2)*t*v+(a-1)*(b-1)*t*v*v
    lo1,hi1 = log_interval(Z)
    lo2,hi2 = log_interval(inv_t)
    lo3,hi3 = log_interval(inv_v)
    lo4,hi4 = log_interval(N)
    lo = (lo1+r*lo2+(r+beta)*lo3)/hi4
    hi = (hi1+r*hi2+(r+beta)*hi3)/lo4
    assert 0 < lo <= hi < F(max_alpha)
    assert hi-lo < F(1,10**25)
    if verbose:
        print(f'q={q}, a={a}, b={b}, errors={bad}, t={t}, v={v}, slack={slack}')
        print(f'  r={r}, beta={beta}, Z={Z}, exponent {float(hi):.12f} < {max_alpha}')
    return hi


def main():
    for a,b,c,maxalpha in [
        (121,130,F(125,2),'0.499872507'),
        (127,129,F(127,2),'0.499471378'),
        (191,200,F(195,2),'0.489579701'),
        (255,257,F(255,2),'0.484137220'),
        (1023,1025,F(1023,2),'0.462458620'),
        (32767,32769,F(32767,2),'0.433342567'),
    ]:
        certificate(a,b,8,c,maxalpha,F(1,10**5))
    print('All exponent inequalities verified with rational bounds.')


if __name__ == '__main__':
    main()
