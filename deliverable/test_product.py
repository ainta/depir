#!/usr/bin/env python3
"""Small checks of §8's binary product construction and private records.

The tests shorten individual intervals by solving small interpolation
systems directly. They exercise the nonlinear cancellation, right padding,
record marginals and the switch, independently of the field-grid tests.
They do not implement or certify the asymptotic recursion.
"""
from itertools import product


def exponents(d, max_sum):
    if d == 1:
        yield from ((a,) for a in range(max_sum+1))
    else:
        for a in range(max_sum+1):
            yield from ((a,) + rest for rest in exponents(d-1, max_sum-a))


def submasks(a):
    b = a
    while b:
        yield b
        b = (b-1) & a
    yield 0


def find_r(d,r,h):
    """Find a formal polynomial with the required low-weight Taylor data."""
    mon = list(exponents(d, 2**r-2))
    system = {}
    for idx,a in enumerate(mon):
        for g in product((0,1),repeat=d):
            slots = [submasks(e) if v else [e] for e,v in zip(a,g)]
            for b in product(*slots):
                if sum(b).bit_count() < h:
                    key = (g,b)
                    system[key] = system.get(key,0) ^ (1<<idx)
    pivots = {}
    for (g,b),row in system.items():
        target = int(all(g) and not any(b))
        while row:
            lead = row.bit_length()-1
            if lead not in pivots:
                pivots[lead] = row,target
                break
            row ^= pivots[lead][0]
            target ^= pivots[lead][1]
        else:
            if target:
                return None
    sol = 0
    for i,(row,t) in sorted(pivots.items()):
        if (row & sol).bit_count()%2 != t:
            sol |= (1<<i)
    return [a for i,a in enumerate(mon) if sol>>i&1]


def mul(a,b,r):
    """Polynomial basis in GF(4), GF(8) or GF(16)."""
    modulus = {2:0b111, 3:0b1011, 4:0b10011}[r]
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a >> r:
            a ^= modulus
    return result


def field_powers(r):
    size = 2**r
    powers = [[1] for _ in range(size)]
    for a, row in enumerate(powers):
        for _ in range(size-1):
            row.append(mul(row[-1],a,r))
        assert row[-1] == int(a != 0)
    return powers


def anf(table):
    """Möbius transform on the Boolean cube. It is its own inverse."""
    out = list(table)
    h = 1
    while h < len(out):
        for start in range(0,len(out),2*h):
            for i in range(start,start+h):
                out[i+h] ^= out[i]
        h *= 2
    return out


def product_table(d,r,h):
    """Solve the interpolation constraints, homogenize, project to the low bit."""
    polys = find_r(d,r,h)
    assert polys and all(sum(x.bit_count() for x in a)<=d+16*h for a in polys)
    for g in product((0,1),repeat=d):
        # Directly check the shifted coefficients by Lucas' criterion.
        for b in exponents(d, 2**r-2):
            if sum(b).bit_count() >= h:
                continue
            parity = sum(all((x & y)==y and (p or x==y) for x,y,p in zip(a,b,g))
                         for a in polys) % 2
            assert parity == int(not any(b) and all(g))
    pows = field_powers(r)
    Q = 2**r-1
    values = bytearray(1<<(r*(d+1)))
    for columns in product(range(Q+1),repeat=d):
        # Multiply V_i factors just once per column tuple.
        base = sum(v << (r*(i+1)) for i,v in enumerate(columns))
        coeff = [0]*(Q+1)
        for a in polys:
            term = 1
            for v,e in zip(columns,a):
                term = mul(term,pows[v][e],r)
            coeff[Q-sum(a)] ^= term
        for u in range(Q+1):
            z = Q ^ u
            val = 0
            for c,factor in zip(coeff,pows[z]):
                val ^= mul(c,factor,r)
            values[base|u] = val & 1
    return values


def cross(g,u,d,r):
    return sum((u << (r*i)) for i in range(d) if (g>>i)&1)


def check_table(d,r,h):
    values = product_table(d,r,h)
    # P is in u and v. The residual is in g, b and u. Bits of v and b are
    # grouped by old slot, and u occupies the least significant r positions.
    Q = (1<<r)-1
    p = anf(values)
    assert all((i>>r).bit_count() <= d+16*h for i,b in enumerate(p) if b)
    residual = bytearray(1<<(d+r*(d+1)))
    for g in range(1<<d):
        for u in range(Q+1):
            shift = cross(g,u,d,r)
            target = int(g+1==1<<d and u==Q)
            for b in range(1<<(r*d)):
                v = b^shift
                residual[(((g<<(r*d))|b)<<r)|u] = values[(v<<r)|u]^target
    poly = anf(residual)
    degree = max((i & Q).bit_count() for i,b in enumerate(poly) if b)
    assert degree <= r-h
    assert all((i>>r).bit_count() <= d+16*h for i,b in enumerate(poly) if b)
    print(f'  d={d}, r={r}, h={h}: {len(residual)} substitutions, '
          f'maximum residual degree {degree} (cap {r-h})')
    return values,poly


def extract(word, skipped):
    low = (1<<skipped)-1
    return (word & low)|((word>>(skipped+1))<<skipped)


def insert(word, skipped):
    low = (1<<skipped)-1
    return (word & low)|((word>>skipped)<<(skipped+1))


def toy_two_records(values,poly):
    """Share four selector bits, with all 12 cross-slot masks in the records.

    The four mixed monomials with d=1, r=3 use the h=2 polynomial. A sends
    a bit for each surviving subset of B labels. Other mixed monomials
    already have at most two B slots. B has a single local output.
    """
    full = 15
    N = 1<<16
    rows = [0]*N
    B = bytearray(N)
    # A's channel for a subset is decoded by multiplying by its incoming bits.
    channels = [sum(1<<u for u in range(16) if u&c==c) for c in range(16)]
    # Precompute rows of the mixed formula with the formal mask bits in A.
    exits = [[0]*16 for _ in range(4)]
    for i in range(4):
        for inp in range(16):
            for j,coef in enumerate(poly):
                if coef and (j>>3)&inp == (j>>3):
                    exits[i][inp] ^= channels[insert(j&7,i)]
    for record in range(N):
        share = record & 15
        masks = record >> 4
        # Monomials with 0, 1 or 2 incoming factors use direct A channels.
        for c in range(16):
            if c.bit_count()<=2 and (share|c)==full:
                rows[record] ^= channels[c]
        B[record] = int(share==full)
        for i in range(4):
            slot = (masks>>(3*i))&7
            rows[record] ^= exits[i][slot|(((share>>i)&1)<<3)]
            B[record] ^= values[(slot<<3)|extract(share,i)]
    # Tape = A share (4 bits) and 4 x 3 fresh pair pads. Both projections
    # must be permutations of the record space for each of 16 secrets.
    for secret in range(16):
        seen = bytearray(N)
        for a in range(16):
            u = a^secret
            shift = sum(extract(u,i)<<(3*i) for i in range(4) if (a>>i)&1)
            for pads in range(1<<12):
                qa = a|(pads<<4)
                qb = u|((pads^shift)<<4)
                seen[qb] += 1
                assert ((rows[qa]>>u)&1)^B[qb] == int(secret==full)
        assert all(x==1 for x in seen)
    print(f'  Two records: {16*N} retrievals, both 16-bit views uniform for all 16 selector strings.')


def ordered_test(one,two):
    """Two old groups of one bit. Allow 2 or 3 incoming slots per group.

    Check that right padding and telescoping respect the residual degree
    bound. An intentionally misaligned formula must fail it.
    """
    good = bad = 0
    for g in range(4):
        for b0 in range(32):
            for b1 in range(32):
                terms = [[],[]]
                for u in range(32):
                    v0 = b0 ^ (u if g&1 else 0)
                    v1 = b1 ^ (u if g&2 else 0)
                    def f(tab,v,start,r):
                        mask = (1<<r)-1
                        return tab[(((v>>start)&mask)<<r)|((u>>start)&mask)]
                    p = f(one,v0,0,2)
                    q = f(one,v1,2,2)
                    p2 = f(two,v0,0,3)
                    q2 = f(two,v1,2,3)
                    qshift = f(one,v1,3,2)
                    target = int(g==3 and u==31)
                    first = p&q&(u>>4)
                    second = (p2^(p&((u>>2)&1)))&qshift
                    third = p&(q2^(q&(u>>4)))
                    terms[0].append(target^first^second^third)
                    terms[1].append(target^first^((p2^p)&qshift)^third)
                def high(t):
                    return any(c and j.bit_count()>3 for j,c in enumerate(anf(t)))
                assert not high(terms[0])
                bad += int(high(terms[1]))
                good += 1
    assert bad>0
    print(f'  Ordered composition: {good} choices of old bits and pads, '
          f'{bad} degree failures if right padding is omitted.')


def switching_test():
    """The equality expansion works even for repeated long labels."""
    checks = 0
    for x,y in product(range(8),repeat=2):
        def local(t,lab):
            a,b,c = ((t>>i)&1 for i in range(3))
            return (a^b,a&c,1^a^b^c,b|c)[lab]
        def indicator(z,t):
            return int(all(((z>>i)&1)==((t>>i)&1) for i in range(3)))
        for i,j,k in product(range(4),repeat=3):
            actual = local(x,i)&local(x,j)&local(y,k)
            expanded = sum(indicator(x,s)*indicator(y,t)*local(s,i)*local(s,j)*local(t,k)
                           for s,t in product(range(8),repeat=2))%2
            assert actual==expanded
            checks += 1
    print(f'  Long-to-short switch: {checks} products, including repeated labels.')


if __name__ == '__main__':
    a,_ = check_table(1,2,1)
    b,poly = check_table(1,3,2)
    check_table(2,4,2)
    check_table(3,4,2)
    ordered_test(a,b)
    toy_two_records(b,poly)
    switching_test()
    print('Boolean product checks passed.')
