#!/usr/bin/env python3
"""Maximum minor degrees and exact probe exponents in Appendix B.

The first calculation operates directly on positive powers of the price
variable. With --compiled the second calculation takes the ordinary rank
of a larger matrix over the binary extension field.
"""
from collections import Counter
from fractions import Fraction as R
from subprocess import run
from check_bounds import log_interval
from check_projective import conic,Field,residue_rank

MOD = 0x1053
Q = 16
ORDER = (3,1,12,4,0,8,6,7,11,13,16,5,9,15,10,2,14)
CASES = [
    (3557,(6,13,18,52),28778,R(912013,10**6),'0.499928'),
    (4096,(4,10,14,45),23620,R(895291,10**6),'0.455433')
]


def add_lower(f,out,p,scalar,shift):
    """out += scalar * T^(-shift) p, keeping just positive powers."""
    assert shift>=0
    for j,c in p.items():
        if j<=shift:
            continue
        a = out.get(j-shift,0) ^ f.mul(scalar,c)
        if a:
            out[j-shift] = a
        else:
            out.pop(j-shift,None)


def eliminate(f,rows):
    """Elimination at infinity by largest current degree.

    A row is a dictionary from column numbers to dictionaries mapping
    positive powers to nonzero coefficients. This function consumes rows.
    """
    hist = Counter()
    while True:
        leading = 0
        for j,row in enumerate(rows):
            for i,cell in row.items():
                d = max(cell)
                if d>leading:
                    j0,i0,leading = j,i,d
        if not leading:
            return hist
        hist[leading] += 1
        pivot = rows.pop(j0)
        p = pivot.pop(i0)
        inv = f.power(p[leading],-1)
        for row in rows:
            entry = row.pop(i0,None)
            while entry:
                k = max(entry)
                scale = f.mul(inv,entry[k])
                shift = leading-k
                add_lower(f,entry,p,scale,shift)
                assert not entry or max(entry)<k
                for col,polynomial in pivot.items():
                    cell = row.get(col,{})
                    add_lower(f,cell,polynomial,scale,shift)
                    if cell:
                        row[col] = cell
                    else:
                        row.pop(col,None)


def shift_polynomials(coefficients,prices):
    """From errors D1-S_l to the positive powers of the marked matrix."""
    L = len(coefficients[0])
    zero = [0]*L
    polynomials = [{} for _ in range(L)]
    assert len(coefficients)==len(prices)
    for current,nxt,d in zip(coefficients,coefficients[1:]+[zero],prices,strict=True):
        assert d>0
        for i,(a,b) in enumerate(zip(current,nxt,strict=True)):
            val = polynomials[i].get(d,0)^a^b
            if val:
                polynomials[i][d] = val
            else:
                polynomials[i].pop(d,None)
    return polynomials


def degree_profile(f,step,coefficients,prices):
    assert all(len(C)*step==f.n for C in coefficients)
    shifts = shift_polynomials(coefficients,prices)
    active = [(1+step*i,poly) for i,poly in enumerate(shifts) if poly]
    hist = Counter()
    for r in range(step):
        rows = []
        for k in range(r,f.q,step):
            # Transpose, with a row for each input monomial X^k.
            rows.append({k-j:poly.copy() for j,poly in active if k&j==j})
        hist += eliminate(f,rows)
    return hist


def expanded_rank(binary,modulus,step,coefficients,prices):
    record = f'{modulus} {step} {len(prices)}\n'
    for price,C in zip(prices,coefficients,strict=True):
        record += ' '.join(str(a) for a in [price]+C)+'\n'
    return int(run([binary],input=record,text=True,capture_output=True,check=True).stdout)


def rate(q,s,widths,prices,delta,v):
    assert sum(widths)==q-1 and 0<v<1 and 1<s<=q
    d = prices[-1]
    capacity = 1+sum(n*v**(d+p) for n,p in zip(widths,(0,)+prices,strict=True))
    budget = R(d*(q-1),2*(s-1)) + R(delta,q)
    l0,h0 = log_interval(capacity)
    l1,h1 = log_interval(1/v)
    lq,hq = log_interval(q)
    return (l0+l1*budget)/hq,(h0+h1*budget)/lq


def main():
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--compiled',help='also run the expanded matrix calculation')
    args = parser.parse_args()
    f = Field(MOD)
    nodes = [0]+[f.powers[i*(f.n//(Q-1))] for i in range(Q-1)]+[None]
    data = [conic(f,4,h,[nodes[i] for i in ORDER]) for h in range(4)]
    sizes = [0]+[len(S) for S,C in data]+[f.n]
    widths = [b-a for a,b in zip(sizes,sizes[1:])]
    assert widths==[45,30,60,120,3840]
    assert all(set(S)<set(T) for (S,C),(T,D) in zip(data,data[1:]))
    coeff = [C for S,C in data]
    ranks = [residue_rank(f,Q-1,C) for C in coeff]
    assert ranks==[1360,1008,720,320]
    print('Appendix B directions, ranks',sizes[1:-1],ranks,flush=True)
    for s,prices,expected,v,bound in CASES:
        hist = degree_profile(f,Q-1,coeff,prices)
        delta = sum(d*r for d,r in hist.items())
        assert sum(hist.values())<=f.q and delta==expected
        print('  Prices',prices,'pivot degrees and counts',sorted(hist.items()),flush=True)
        if args.compiled:
            r = expanded_rank(args.compiled,MOD,Q-1,coeff,prices)
            assert r==delta
            print(f'  Expanded dimension {prices[-1]*f.q}, rank {r}',flush=True)
        low,high = rate(f.q,s,widths,prices,delta,v)
        assert high<R(bound) and 0<=high-low<R(1,10**25)
        print(f'  {s} servers, max degree {delta}, limiting exponent '
              f'{float(high):.12f} < {bound}',flush=True)
    print('All minor degree certificates passed.')


if __name__=='__main__':
    main()

