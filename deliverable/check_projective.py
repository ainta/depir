#!/usr/bin/env python3
"""Nested projective directions for the first derivative in binary fields.

All operations up to the final printing of decimals use integers and
fractions. The ranks are computed from rows of the monomial matrix by
sparse elimination within each input residue modulo Q-1.
"""
from fractions import Fraction as F
from check_additive import Field, log_interval


def conic(f, b, h, nodes=None):
    """Use the first 2^(h+1)+1 of Q+1 projective nodes. None is infinity."""
    Q = 1 << b
    assert Q**3 == f.q and 0 <= h < b
    tau = 2
    subfield = [0]+[f.powers[i*(f.n//(Q-1))] for i in range(Q-1)]
    if nodes is None:
        nodes = subfield+[None]
        if b == 4:
            order = [0,1,3,4,12,2,5,6,7,8,9,10,11,13,14,15,16]
            nodes = [nodes[i] for i in order]
    assert set(nodes) == set(subfield+[None]) and len(nodes) == Q+1
    D = 1 << (h+1)
    chosen = nodes[:D+1]
    d = Q//D
    finite = [f.power(c,d) for c in chosen if c is not None]
    target = f.power(tau,d)
    # Evaluate a polynomial of degree <= D at target. At infinity
    # the given datum is the coefficient of degree D.
    weights = f.lagrange(finite,target)
    if None in chosen:
        weights.insert(chosen.index(None),f.product(target ^ c for c in finite))
    for j in range(D+1):
        assert f.sum(f.mul(w, int(j==D) if c is None else f.power(c,d*j))
                     for c,w in zip(chosen,weights)) == f.power(target,j)
    v = f.power(tau,Q)
    z = f.power(v,Q)
    den = f.mul(tau^v,tau^z)
    def direction(c):
        value = 1 if c is None else f.mul(c^v,c^z)
        return f.power(f.mul(value,f.power(den,-1)),Q//2)
    theta = [direction(c) for c in chosen]
    lines = [(y,f.mul(w,y)) for y,w in zip(theta,weights)]
    assert all(y and w for y,w in lines)
    # Each pair (y,w) means a weight w/u at the shifts u in y*F_Q^*.
    stencil = {f.mul(y,t): f.mul(w,f.power(f.mul(y,t),-1))
               for y,w in lines for t in subfield[1:]}
    assert len(stencil) == (Q-1)*(D+1)
    coeff = [int(e==0)^f.sum(f.mul(w,f.power(y,(Q-1)*e)) for y,w in lines)
             for e in range(f.n//(Q-1))]
    assert coeff[0] == 0
    return stencil,coeff


def residue_rank(f, step, coeff, return_pivots=False):
    """Coefficient of output X^(k-j) is C[(j-1)/step] for j a submask
    of k and j = 1 mod step. Distinct input residues have disjoint outputs.
    Entries are keyed by the actual output degree, including degree zero.
    """
    assert step > 1 and f.n == len(coeff)*step
    derivatives = [(1+step*e,c) for e,c in enumerate(coeff) if c]
    powers,logs = f.powers,f.log
    pivots = []
    for residue in range(step):
        basis = {}
        for k in range(residue,f.q,step):
            row = {k-j:c for j,c in derivatives if k&j==j}
            while row:
                index = max(row)
                scale = logs[row[index]]
                if index not in basis:
                    basis[index] = [(i,(logs[c]-scale)%f.n) for i,c in row.items()]
                    pivots.append(k)
                    break
                for i,delta in basis[index]:
                    w = row.get(i,0)^powers[scale+delta]
                    if w:
                        row[i] = w
                    else:
                        del row[i]
    return sorted(pivots) if return_pivots else len(pivots)


def ranks_for(f,b,nodes=None,verbose=True,compiled=None):
    sizes,ranks = [],[]
    prev = set()
    for h in range(b):
        stencil,C = conic(f,b,h,nodes)
        assert prev < set(stencil)
        prev = set(stencil)
        if compiled is None:
            rank = residue_rank(f,(1<<b)-1,C)
        else:
            import subprocess
            binary,modulus = compiled
            record = ' '.join(map(str,[modulus,(1<<b)-1]+C))
            result = subprocess.run([binary],input=record,text=True,
                                    capture_output=True,check=True)
            rank = int(result.stdout)
            if f.q <= 4096:
                assert rank==residue_rank(f,(1<<b)-1,C)
        if f.q <= 512:
            # Check every moment, then independently rank the full matrix.
            for j in range(f.q):
                got = int(j==1)^f.sum(f.mul(c,f.power(y,j)) for y,c in stencil.items())
                e,t = divmod(j-1,(1<<b)-1)
                assert got == (0 if t else C[e])
            v = [0]+[f.power(y,-1)^stencil.get(y,0) for y in range(1,f.q)]
            assert f.rank([v[x^y] for y in range(f.q)] for x in range(f.q)) == rank
        if verbose:
            print(f"  level={h}, offsets={len(stencil)}, rank={rank}",flush=True)
        sizes.append(len(stencil))
        ranks.append(rank)
    return sizes,ranks


def limit(q,s,sizes,ranks,weights):
    """Exact upper and lower bounds for the cross-entropy limit."""
    ends = [0,1]+[x+1 for x in sizes]+[q]
    counts = [j-i for i,j in zip(ends,ends[1:])]
    tails = [F(1),F(q-1,2*(s-1))]+[F(r,q) for r in ranks]+[F(0)]
    masses = [a-b for a,b in zip(tails,tails[1:])]
    assert len(weights) == len(masses) == len(counts)
    assert min(counts)>0 and sum(counts)==q
    assert min(masses)>0 and sum(masses)==1
    assert all(a>=b>0 for a,b in zip(weights,weights[1:]))
    assert weights[1]**2 <= weights[0]*weights[-1]
    total = sum(x*y for x,y in zip(counts,weights))
    logs = [log_interval(F(total,x)) for x in weights]
    a,b = [sum(m*y for m,y in zip(masses,col)) for col in zip(*logs)]
    c,d = log_interval(q)
    return a/d,b/c


CASES = [
    # (b, modulus, expected ranks, certificates)
    (4,0x1053,[1360,1008,722,320],[
        (3579,[46414881,372053,286458,116374,81787,2983],'0.499987'),
        (3600,[46613595,370642,286458,116374,81787,2948],'0.498049'),
        (3700,[47533784,363922,286458,116374,81787,2787],'0.489074'),
        (3800,[48413110,357220,286458,116374,81787,2636],'0.480507'),
        (3870,[49005837,352546,286458,116374,81787,2537],'0.474737'),
        (3900,[49254378,350548,286458,116374,81787,2495],'0.472318'),
        (4000,[50060141,343918,286458,116374,81787,2363],'0.464483'),
        (4096,[50802434,337600,286458,116374,81787,2244],'0.457272')]),
    (5,0x8003,[10912,8160,6088,4384,1536],[
        (32768,[53466501,117191,117191,50994,20969,17523,257],'0.411833')])
]


LARGE = (6,0x40027,[87360,65472,49390,37126,26590,7168],[
    (262144,[55763074452,42851635,42851635,24344429,9282430,3987267,3675052,32930],
     '0.380661')])


def main():
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--compiled',metavar='RANK_TOOL',
                        help='use compiled rank_blocks.cpp and include q=262144')
    args = parser.parse_args()
    for b,mod,expected,certs in CASES+([LARGE] if args.compiled else []):
        f = Field(mod)
        print("Projective case",f.q,hex(mod),flush=True)
        tool = (args.compiled,mod) if args.compiled else None
        sizes,ranks = ranks_for(f,b,compiled=tool)
        assert ranks==expected
        for s,weights,bound in certs:
            lo,hi = limit(f.q,s,sizes,ranks,weights)
            assert 0 < lo <= hi < F(bound) and hi-lo < F(1,10**25)
            print(f"  {s} servers, limiting exponent {float(hi):.12f} < {bound}",flush=True)
    print("All projective certificates passed.")


if __name__=="__main__":
    main()
