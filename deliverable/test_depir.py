#!/usr/bin/env python3
"""Exact small-block checks. We test every interpolation basis vector and
all target-mask pairs for one fixed random database per exhaustive case. This program uses only the Python standard library.
"""
from collections import Counter
from itertools import product
from math import comb, prod
from random import Random
from depir import Block, hermite_zero, multiply, eval_at

rng = Random(20261219)


def jet_for_monomial(b,z,x,r,L):
    """Independent binomial expansion of prod (x_i + r_i Z)^(E*k_i)."""
    h = [1]+[0]*(L-1)
    for k,v,d in zip(z,x,r):
        den = k*b.E
        w = [comb(den,j)*pow(v,den-j,b.p)*pow(d,j,b.p)%b.p
             for j in range(min(den+1,L))]
        h = multiply(h,w,L,b.p)
    return h


def exhaust_rows(b):
    """Check every retained monomial by multiplying the recovered weight
    row by the full code matrix for the all-ones slope and a random slope."""
    ys = {y:[prod(pow(v,k,b.p) for v,k in zip(y,z))%b.p
             for z in b.exps] for y in b.grid}
    checked = 0
    for x in product(range(b.p),repeat=b.m):
        length = max(0,b.R+1-2*x.count(0))
        addresses = list(b.addresses(x))
        assert len(set(addresses))==len(addresses)
        for y in addresses:
            costs = [b.cost[a*pow(v,-b.E,b.p)%b.p] if v else 2 for v,a in zip(x,y)]
            assert sum(c>0 for c in costs)<=b.R
            assert sum(costs)<=b.R+b.B
        if not length:
            assert not addresses
            continue
        masks = [(1,)*b.m,tuple(rng.randrange(b.p) for _ in range(b.m))]
        for r in masks:
            rows = [[0]*length for _ in b.exps]
            for y in addresses:
                weights = b.address_weight(x,y,r)
                for i,val in enumerate(ys[y]):
                    for j,w in enumerate(weights):
                        rows[i][j] += w*val
            for z,row in zip(b.exps,rows):
                expected = jet_for_monomial(b,z,x,r,length)
                assert [s%b.p for s in row]==expected, (z,x,r,row,expected)
                checked += 1
    return checked


def full_test(b):
    n = len(b.targets)
    # Check the interpolation map on a basis.
    for k in range(n):
        db = [int(i==k) for i in range(n)]
        t = b.preprocess(db)
        assert [t[y] for y in b.targets]==db
    counts = 0
    views = {}
    data = [rng.randrange(b.p) for _ in range(n)]
    table = b.preprocess(data)
    for i in range(n):
        obs = {u:Counter() for u in range(1,b.p)}
        for r in product(range(b.p),repeat=b.m):
            q = b.query(i,r)
            ans = {u:b.answer(table,x) for u,x in q.items()}
            for u,x in q.items():
                obs[u][x]+=1
            assert b.reconstruct(q,ans,r)==data[i]
            counts += 1
        for u,ct in obs.items():
            assert len(ct)==b.p**b.m and set(ct.values())=={1}
            if i == 0:
                views[u]=ct
            assert views[u]==ct
    return counts


def extra_cases():
    trials = 0
    # Positive multiplicities at zero coordinates, E>1, and second derivatives.
    for params in [(7,2,3,3,10,1),(13,2,3,3,10,1),(13,3,4,2,21,1),(31,5,6,2,35,1)]:
        b = Block(*params)
        p=b.p
        for _ in range(16):
            coeffs = {z:rng.randrange(p) for z in rng.sample(b.exps,min(12,len(b.exps)))}
            vals = {y:b.evaluate(coeffs,y) for y in b.grid}
            i = rng.randrange(len(b.targets))
            r = list(rng.randrange(p) for _ in range(b.m))
            r[0]= -b.root[b.targets[i][0]] % p
            q = b.query(i,r)
            ans = {t:b.answer(vals,x) for t,x in q.items()}
            assert b.reconstruct(q,ans,r)==vals[b.targets[i]]
            trials+=1
    return trials


def test_higher_orders():
    # Hasse jets continue to work beyond the characteristic.
    for p in [5,7,13]:
        for _ in range(60):
            mult = {t:rng.randrange(0,2*p+1) for t in range(1,p)}
            c = [rng.randrange(p) for _ in range(sum(mult.values()))]
            if not c:
                continue
            jets = {t:[sum(comb(k,j)*c[k]*pow(t,k-j,p) for k in range(j,len(c)))%p
                       for j in range(s)] for t,s in mult.items()}
            assert hermite_zero(jets,p)==c[0]


if __name__ == '__main__':
    for pars in [(7,2,3,2,6,0),(7,2,3,2,6,1),(7,2,3,2,10,1),(13,2,3,2,8,1)]:
        b=Block(*pars)
        print('Block',pars,'dimension',len(b.rows),'verified monomial jets',exhaust_rows(b),flush=True)
        if b.p==7:
            print('  exhaustive target-mask pairs and marginal checks',full_test(b),flush=True)
    print('Extra retrieval trials with a forced zero',extra_cases())
    test_higher_orders()
    print('All checks passed.')
