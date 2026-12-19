#!/usr/bin/env python3
"""The ordered basis of Section 6.2 on a small, nontrivial test.

We exercise the algebra with F16, two independent letters and deliberately
small toy prices so that truncation actually discards summands. The prices
in the asymptotic theorem only become useful over much larger fields.
"""
from itertools import product
from random import Random
from test_stages import (f,q,jet,dot,points,S0,S1,kernel,rref,plus_scalar,
                         direct_jet)


def ident(n):
    return [[int(i==j) for i in range(n)] for j in range(n)]


def inverse(A):
    n = len(A)
    B,h = rref([a+b for a,b in zip(A,ident(n))],n)
    assert len(h)==n
    return [row[n:] for row in B]


def product_matrix(A,B):
    return [[dot(a,b) for b in zip(*B)] for a in A]


def permuted_lu(A):
    n = len(A)
    U,L,P = [r[:] for r in A],ident(n),list(range(n))
    for i in range(n):
        j = next(k for k in range(i,n) if U[k][i])
        U[i],U[j] = U[j],U[i]
        P[i],P[j] = P[j],P[i]
        L[i][:i],L[j][:i] = L[j][:i],L[i][:i]
        for k in range(i+1,n):
            L[k][i] = f.mul(U[k][i],f.power(U[i][i],-1))
            plus_scalar(U[k],U[i],L[k][i])
    assert [A[j] for j in P]==product_matrix(L,U)
    return P,L,U


def transform(A,c):
    # Apply A on each of two axes, then return the flat vector.
    a = [c[j:j+q] for j in range(0,q*q,q)]
    out = product_matrix(product_matrix(A,a),list(zip(*A)))
    return [v for row in out for v in row]


def combine(s,t):
    return {y:s.get(y,0)^t.get(y,0) for y in set(s)|set(t)}


def residual(a,S):
    rows = []
    for x in range(q):
        v = jet(x,a)
        for y,c in S.items():
            plus_scalar(v,jet(x^y,0),c)
        rows.append(v)
    return rows


def make_flag(first):
    exact = {y:f.power(y,-1) for y in range(1,q)}
    levels = {1:[S0,S1,exact],
              2:[{y:f.mul(c,c) for y,c in S.items()} for S in
                 (S0 if first==2 else {},S1,exact)]}
    errors = {a:[residual(a,S) for S in stencils] for a,stencils in levels.items()}
    basis,cost = [],[]
    prices = [1,5,9]
    for l in range(3):
        rows = [v for a in (1,2) for j in range(l,3)
                if levels[a][j] for v in errors[a][j]]
        for e in kernel(rows,q):
            if f.rank(basis+[e])>len(basis):
                basis.append(e)
                cost.append(prices[l])
    assert len(basis)==q and cost==sorted(cost)
    moves = {}
    for y in range(q):
        if y==0:
            moves[y]=[(0,0,1)]
            continue
        moves[y]=[]
    for a in (1,2):
        old = {}
        for S,d in zip(levels[a],prices):
            diff = combine(S,old)
            for y,c in diff.items():
                if c:
                    moves[y].append((a,d,c))
            p = 1 if a<=first else 5
            for w,e in zip(cost,basis):
                if d>max(p,w):
                    for x in range(q):
                        assert f.sum(f.mul(c,dot(jet(x^y,0),e))
                                     for y,c in diff.items())==0
            old = S
    return basis,cost,moves


def address_list(moves,price):
    addresses,removed = {},0
    cheap = {y:min(d for a,d,c in row) for y,row in moves.items()}
    for y,z in points:
        weights = {}
        for (a,d,c),(b,e,h) in product(moves[y],moves[z]):
            if a+b>2:
                continue
            if d+e>price:
                removed+=1
                continue
            weights[a,b] = weights.get((a,b),0)^f.mul(c,h)
        if cheap[y]+cheap[z]<=price:
            addresses[y,z]=[(a,b,c) for (a,b),c in weights.items() if c]
        else:
            assert not weights
    assert removed>0 and len(addresses)<q*q
    return addresses,removed


def run(first,W):
    basis,cost,moves = make_flag(first)
    allowed = [cost[i]+cost[j]<=W for i,j in points]
    n = sum(allowed)
    assert 0<n<q*q
    B = [list(row) for row in zip(*basis)]
    V = [jet(x,0) for x in range(q)]
    A = product_matrix(V,B)
    P,L,U = permuted_lu(A)
    Li,Ui = inverse(L),inverse(U)
    assert product_matrix(L,Li)==ident(q) and product_matrix(U,Ui)==ident(q)
    def project(vec):
        return [v if b else 0 for v,b in zip(vec,allowed)]
    info = [(P[i],P[j]) for (i,j),b in zip(points,allowed) if b]
    price = W+max(2,1 if first==2 else 5)
    addresses,removed = address_list(moves,price)
    # Interpolate at T=0 from Taylor coefficients at all 15 nonzero nodes.
    D = 3*(q-1)
    H = [[f.power(t,k-a) if a&k==a else 0 for k in range(D)]
         for t in range(1,q) for a in range(3)]
    decoder = inverse(H)[0]
    rng = Random(701+first+W)
    checked = catch = 0
    for _ in range(2):
        data = [rng.randrange(q) for _ in range(n)]
        stream = iter(data)
        rhs = [next(stream) if b else 0 for b in allowed]
        z = project(transform(Li,rhs))
        code = project(transform(Ui,z))
        table = dict(zip(points,transform(A,code)))
        assert [table[t] for t in info]==data
        coeff = transform(B,code)
        assert transform(V,coeff)==list(table.values())
        for idx in [0,n-1]+rng.sample(range(n),5):
            u = info[idx]
            for mask in ((0,0),u,(rng.randrange(q),rng.randrange(q))):
                jetlist = []
                for t in range(1,q):
                    x = tuple(a^f.mul(t,b) for a,b in zip(u,mask))
                    observed = [0,0,0]
                    for (y,z),terms in addresses.items():
                        v = table[x[0]^y,x[1]^z]
                        for a,b,c in terms:
                            observed[a+b] ^= f.product(
                                [v,c,f.power(mask[0],a),f.power(mask[1],b)])
                    expect = direct_jet(coeff,x,mask)
                    assert observed==expect
                    # A negative control. Discarding offsets alone without
                    # truncating the operator prices would give wrong jets.
                    if not catch and all(mask):
                        val = 0
                        for y,z in addresses:
                            if y and z:
                                val ^= f.product([table[x[0]^y,x[1]^z],
                                                  f.power(y,-1),f.power(z,-1)])
                        expected_mixed = dot([f.mul(c,d) for c in jet(x[0],1)
                                              for d in jet(x[1],1)],coeff)
                        catch += int(val!=expected_mixed)
                    jetlist.extend(observed)
                assert dot(jetlist,decoder)==data[idx]
                checked+=1
    print(f"  orders on first level={first}, budget={W}, letter counts="
          f"{[cost.count(c) for c in (1,5,9)]}, dimension={n}, probes={len(addresses)}, "
          f"removed={removed}, retrievals={checked}, jets={checked*(q-1)}, "
          f"naive truncation counterexample={bool(catch)}",flush=True)
    return catch


if __name__=="__main__":
    assert sum(run(*config) for config in [(1,6),(2,6),(2,10)])>0
    print("All ordered-basis checks passed.")
