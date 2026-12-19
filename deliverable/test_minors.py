#!/usr/bin/env python3
"""Small independent test of alternating blocks, price truncation and PIR.

Use five coordinates over F4. Four are in an alternant. The fifth is
arbitrary. Interpolate arbitrary input, then retrieve along masked lines.
An oracle computes each jet directly from products of coordinate differences.
"""
from itertools import combinations,permutations,product
from random import Random
from check_additive import Field
from check_minors import eliminate

f = Field(0b111)
q,m = f.q,5
points = list(product(range(q),repeat=m))
labels = (1,2)
R = 4                   # degree 6+3, need 2*(4+1)>9
QROW = tuple(range(q))
nodes = tuple(range(m))


def dot(v,w):
    return f.sum(f.mul(a,b) for a,b in zip(v,w,strict=True))


def independent(rows):
    pivots = {}
    for i,row in enumerate(rows):
        w = list(row)
        for j,a in enumerate(w):
            if not a:
                continue
            if j not in pivots:
                pivots[j] = [f.mul(b,f.power(a,-1)) for b in w]
                yield i
                break
            for k,b in enumerate(pivots[j]):
                w[k] ^= f.mul(a,b)


def inverse(A):
    n = len(A)
    B = [list(r)+[int(j==i) for j in range(n)] for i,r in enumerate(A)]
    for j in range(n):
        k = next(k for k in range(j,n) if B[k][j])
        B[k],B[j] = B[j],B[k]
        v = f.power(B[j][j],-1)
        B[j] = [f.mul(x,v) for x in B[j]]
        for k in range(n):
            if k==j:
                continue
            v = B[k][j]
            B[k] = [x^f.mul(v,y) for x,y in zip(B[k],B[j])]
    return [row[n:] for row in B]


def chain_basis():
    # Each selected word is the lexicographically first monomial
    # of the corresponding alternating sum.
    B = []
    for word in points:
        for subset in combinations(nodes,4):
            if tuple(word[j] for j in subset)==QROW:
                i = next(i for i in nodes if i not in subset)
                B.append((subset,i,word[i]))
                break
    assert len(B)==16
    return B


def factors(basis_word):
    subset,i,d = basis_word
    return list(combinations(subset,2))+[(i,None)]*d


def entry(x,b):
    return f.product(x[i]^(0 if j is None else x[j]) for i,j in factors(b))


def direct(basis,coeff,x,r):
    out = [0]*(R+1)
    for b,c in zip(basis,coeff,strict=True):
        p = [c]+[0]*R
        for i,j in factors(b):
            a = x[i]^(0 if j is None else x[j])
            t = r[i]^(0 if j is None else r[j])
            p = [f.mul(a,p[k])^(f.mul(t,p[k-1]) if k else 0) for k in range(R+1)]
        out = [a^b for a,b in zip(out,p)]
    return out


def mulpoly(p,q):
    out = {}
    for a,c in p.items():
        for b,d in q.items():
            out[a+b] = out.get(a+b,0)^f.mul(c,d)
    return {j:c for j,c in out.items() if c}


def max_minor(A):
    # Brute-force expansion of every minor in characteristic two.
    top = 0
    for k in range(1,q+1):
        for rows in combinations(QROW,k):
            for cols in combinations(QROW,k):
                p = {}
                for perm in permutations(cols):
                    term = {0:1}
                    for i,j in zip(rows,perm):
                        term = mulpoly(term,A[i][j])
                    for a,c in term.items():
                        p[a] = p.get(a,0)^c
                top = max([top]+[d for d,c in p.items() if c])
    return top


def check_degrees():
    rng = Random(404)
    for trial in range(30):
        A = [[{d:v for d in range(5) if (v:=rng.randrange(q)) and rng.randrange(3)}
              for _ in QROW] for _ in QROW]
        if trial%2:
            A[3] = [e.copy() for e in A[1]]
        rows = [{j:high for j,p in enumerate(row)
                 if (high:={d:c for d,c in p.items() if d})} for row in A]
        hist = eliminate(f,rows)
        assert max_minor(A)==sum(a*b for a,b in hist.items())
    # Concrete marker M = S + T(D1-S) with S=I+T_1.
    A = [[{0:int((i^j)<=1),1:int((i^j)<=1)^inv[i^j]} for j in QROW] for i in QROW]
    assert max_minor(A)==2
    print('All 31 small exhaustive minor checks passed.',flush=True)


inv = [0]+[f.power(y,-1) for y in range(1,q)]
price = [0,1,2,2]
cap = R+2+1
addresses = [y for y in points if sum(price[a] for a in y)<=cap]
assert len(addresses)<len(points)


def local(y,r):
    # (Taylor order, cost-marker power, coefficient).
    # On F4 the Lagrange polynomial for offset y is 1+(X+y)^3.
    part = int(y<=1)
    return [(a,d,c) for a,d,c in [(0,0,int(y==0)),(1,1,f.mul(part,r)),
           (1,2,f.mul(inv[y]^part,r)),(2,2,f.mul(y,f.power(r,2))),(3,3,f.power(r,3))]
            if c]


def probe(table,x,r):
    jets = [0]*(R+1)
    all_prices = [0]*(R+1)
    choices = [[local(y,ri) for y in QROW] for ri in r]
    for y in addresses:
        v = table[tuple(a^b for a,b in zip(x,y))]
        if not v:
            continue
        terms = {(0,0):v}
        for i,b in enumerate(y):
            tmp = {}
            for (a,d),c in terms.items():
                for h,w,v0 in choices[i][b]:
                    if a+h<=R:
                        key = a+h,d+w
                        tmp[key] = tmp.get(key,0)^f.mul(c,v0)
            terms = {p:c for p,c in tmp.items() if c}
        for (a,d),c in terms.items():
            all_prices[a] ^= c
            if d<=cap:
                jets[a] ^= c
    return jets,all_prices


def run():
    check_degrees()
    B = chain_basis()
    evals = [[entry(x,b) for b in B] for x in points]
    chosen = list(independent(evals))
    assert len(chosen)==len(B)
    encode = inverse([evals[i] for i in chosen])
    H = [[f.power(x,k-a) if a&k==a else 0 for k in range(10)]
         for x in labels for a in range(R+1)]
    decode = inverse(H)[0]
    rng = Random(277)
    wrong = requests = 0
    for _ in range(2):
        db = [rng.randrange(q) for _ in B]
        coeff = [dot(row,db) for row in encode]
        table = {x:dot(row,coeff) for x,row in zip(points,evals)}
        for h,ix in enumerate(chosen):
            u = points[ix]
            assert table[u]==db[h]
            for r in [points[0],u,rng.choice(points),(1,1,2,2,3)]:
                jets = []
                for t in labels:
                    x = tuple(a^f.mul(t,b) for a,b in zip(u,r))
                    seen,naive = probe(table,x,r)
                    assert seen==direct(B,coeff,x,r)
                    wrong += int(seen!=naive)
                    jets.extend(seen)
                assert dot(decode,jets)==db[h]
                requests += 1
    assert wrong>0
    print(f'Dimension {len(B)}, probes {len(addresses)}/{len(points)}, '
          f'requests {requests}, jets {2*requests}, untruncated mistakes {wrong}.')
    print('All alternating-block checks passed.')


if __name__=='__main__':
    run()

