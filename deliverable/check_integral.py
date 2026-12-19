#!/usr/bin/env python3
"""A second rational enclosure for the Gaussian expression in Appendix C.

This implementation uses nonnegative series and interval division. It does
not import the Taylor bound, the field code, or a numerical special function.
Only the human-readable display uses decimal notation.
"""
from fractions import Fraction as F
from math import isqrt


def density_bounds():
    # pi/4 = atan(1/2)+atan(1/3) by the tangent addition formula.
    def bounds(q):
        s = sum(F((-1) ** j, (2*j+1) * q ** (2*j+1)) for j in range(80))
        return s, s + F(1, 161 * q ** 161)
    a, b = bounds(2)
    c, d = bounds(3)
    lo, hi = 4*(a+c), 4*(b+d)
    # Enclose 1/sqrt(2*pi) by consecutive multiples of 10^(-36).
    base = 10**36
    k = isqrt((base**2) // (2*hi))
    low, high = F(k, base), F(k+1, base)
    assert 0 < lo < hi and 2*hi*low**2 <= 1 < 2*lo*high**2
    return low, high


def series(x, shift):
    # Sum x^j / ((1+shift)...(j+shift)), starting at j=0.
    assert x >= 0 and shift >= 0
    partial = term = F(1)
    for j in range(1, 169):
        term *= x / (j+shift)
        partial += term
    ratio = x / (169+shift)
    assert 0 <= ratio < 1
    return partial, partial + term*ratio/(1-ratio)


def enclosure():
    mu, lam = F(836424, 10**6), F(285372, 10**6)
    rho0, rho1 = density_bounds()
    low = high = mu/2-lam
    for a in range(11):
        z = mu*a-lam
        x = z*z/2
        # I(x) = int_0^1 exp(x*(1-y^2)) dy. The j-th integral of
        # (1-y^2)^j divided by j! is 1/((3/2)...(j+1/2)).
        # Integration by parts gives the successive ratios 1/(j+1/2).
        i0, i1 = series(x, F(1, 2))
        e0, e1 = series(x, F(0))
        # E[(G-z)_+] = rho*(1+2*x*I(x))/exp(x)-z/2 for either sign.
        lower = rho0*(1+2*x*i0)/e1-z/2
        upper = rho1*(1+2*x*i1)/e0-z/2
        assert 0 <= lower <= upper
        low += lower
        high += upper
    # For z>0, E[(G-z)_+] <= rho*exp(-z^2/2). At a=11 the
    # successive ratio of these upper bounds is <= 1/(1+mu*z).
    z = mu*11-lam
    assert z > 0
    ratio = 1/(1+mu*z)
    exp_lo, _ = series(z*z/2, F(0))
    high += rho1 / (exp_lo*(1-ratio))
    assert 0 < high-low < F(1, 10**16)
    assert high < F(915679012, 10**9)
    return low, high


if __name__ == '__main__':
    lo, hi = enclosure()
    scale = 10**16
    a = (lo*scale).__floor__()
    b = (hi*scale).__ceil__()
    assert 0 < a < lo*scale <= hi*scale < b < scale
    assert (a, b) == (9156790114386956, 9156790114386957)
    print(f'  Positive-series enclosure: 0.{a:016d} < C < 0.{b:016d}')
