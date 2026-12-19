#!/usr/bin/env python3
"""Verify the low-weight Hasse construction and the cyclic-carry lemma.

For small parameters, explicitly compute the moment of every translation
stencil for every exponent of the prescribed Hamming weight. The larger
checks exercise the counting lemma on integers without a field table.
"""
from itertools import combinations
from check_additive import Field


def exponents(u,h):
    for size in range(h):
        for bits in combinations(range(u),size):
            yield sum(1<<b for b in bits)


def rotated(u,b,h,a,j):
    """Check the digit support and the lowest-digit selector property."""
    q,Q = 1<<u,1<<b
    assert u%b==0 and j.bit_count()<h and j%(Q-1)==a
    assert 0<a and (a<<h)<Q-1
    k = (j<<h)%(q-1)
    digits = [(k>>v)%(1<<b) for v in range(0,u,b)]
    assert sum(digits)<=h*(a<<h)
    assert (max(digits[1:],default=0)==0) == (j==a)
    return digits


def check_integer(u,b,h,A):
    count = matches = 0
    Q = 1<<b
    for j in exponents(u,h):
        a = j%(Q-1)
        if 0<a<=A:
            rotated(u,b,h,a,j)
            matches+=1
        count+=1
    print(f"  u={u}, b={b}, h={h}, A={A}, integers={count}, filtered={matches}")
    return count


def direction_data(f,b):
    """The degree t-1 curve carrying the target e0 at a primitive element."""
    u,Q = f.u,1<<b
    assert u%b==0
    t = u//b
    tau = f.powers[1]
    sub = [0]+[f.powers[i*(f.n//(Q-1))] for i in range(Q-1)]
    assert len(set(sub))==Q and all(f.power(x,Q)==x for x in sub)
    conjugates = [f.power(tau,Q**i) for i in range(t)]
    assert len(set(conjugates))==t
    # Interpolating on all Q nodes at tau checks the target e0.
    weights = f.lagrange(sub,tau)
    points = [f.lagrange(conjugates,c)[0] for c in sub]
    assert all(f.sum(f.mul(v,f.power(z,Q**i)) for v,z in zip(weights,points))==int(i==0)
               for i in range(t))
    return list(zip(weights,points)),sub


def check_field(mod,b,h,A):
    f = Field(mod)
    u,q,Q = f.u,f.q,1<<b
    t = u//b
    data,sub = direction_data(f,b)
    assert (A<<h)<Q-1
    checked = 0
    for a in range(1,A+1):
        # Use actual maximum digit sum to allow small examples; the
        # asymptotic sufficient inequality is purposely conservative.
        allowed = list(exponents(u,h))
        filtered = [j for j in allowed if j%(Q-1)==a]
        sums = [sum(rotated(u,b,h,a,j)) for j in filtered]
        assert max(sums,default=0)*(t-1)<Q
        # The actual interpolant needs deg+1 subfield nodes.
        size = max(sums,default=0)*(t-1)+1
        weights = f.lagrange(sub[:size],f.powers[1])
        # Combine duplicate offsets in the sum of subfield lines.
        stencil = {}
        for v,(_,z) in zip(weights,data):
            theta = f.power(z,1<<h)
            for w in sub[1:]:
                y = f.mul(w,theta)
                stencil[y] = stencil.get(y,0)^f.mul(v,f.power(w,-a))
        assert len(stencil)<=Q*Q
        for j in allowed:
            val = f.sum(f.mul(c,f.power(y,j)) for y,c in stencil.items())
            assert val==int(a==j),(q,h,a,j,val)
            checked+=1
        print(f"  q={q}, Q={Q}, h={h}, order={a}, offsets={len(stencil)}, "
              f"filtered={len(filtered)}, max degree={max(sums,default=0)*(t-1)}")
    return checked


if __name__=="__main__":
    print("Integer digit checks")
    total = sum(check_integer(*case) for case in
                [(12,6,4,3),(16,8,5,7),(24,12,7,24),(32,8,4,7),(48,12,5,48)])
    print("Integer total",total)
    print("Explicit field stencils")
    fields = [(0x11d,4,3,1),(0x1053,6,4,2),(0x1002d,8,4,4)]
    print("Verified moments",sum(check_field(*args) for args in fields))
    print("All curve checks passed.")

