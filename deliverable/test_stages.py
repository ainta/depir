#!/usr/bin/env python3
"""Two-stage exact recovery on a 16 by 16 table.

Construct the simultaneous good space by elimination of constraints,
select independent information points, solve for arbitrary values, then
decode masked line queries from restricted probes. Check every recovered
jet against a separately computed binomial formula.
"""
from collections import defaultdict
from itertools import product
from random import Random

from check_additive import Field, approximation

rng = Random(20261219)
f = Field(0x13)
q = f.q
points = list(product(range(q),repeat=2))
D,B0,B1,labels = 26,1,0,10
R = D//labels
assert R == 2
S0,C0 = approximation(f,0)
S1,C1 = approximation(f,1)
assert set(S0)<set(S1) and len(S0)==6 and len(S1)==9


def plus_scalar(target,source,c):
    if not c:
        return
    for i,a in enumerate(source):
        if a:
            target[i] ^= f.mul(a,c)


def dot(a,b):
    return f.sum(f.mul(x,y) for x,y in zip(a,b,strict=True))


def rref(rows,n):
    """RREF, returning the pivot columns."""
    M = [list(r) for r in rows if any(r)]
    pivots = []
    d = 0
    for i in range(n):
        j = next((j for j in range(d,len(M)) if M[j][i]),None)
        if j is None:
            continue
        M[j],M[d] = M[d],M[j]
        c = f.power(M[d][i],-1)
        M[d] = [f.mul(x,c) for x in M[d]]
        for j in range(len(M)):
            if j!=d:
                plus_scalar(M[j],M[d],M[j][i])
        pivots.append(i)
        d+=1
    assert all(not any(r) for r in M[d:])
    return M[:d],pivots


def kernel(rows,n):
    matrix,pivots = rref(rows,n)
    words = []
    for i in range(n):
        if i in pivots:
            continue
        w = [0]*n
        w[i] = 1
        for row,j in zip(matrix,pivots):
            w[j] = row[i]
        assert all(dot(w,row)==0 for row in matrix)
        words.append(w)
    return words


def jet(x,a):
    # X^k at x+Z in the monomial basis.
    return [f.power(x,k-a) if a&k==a else 0 for k in range(q)]


def residual(S):
    rows = []
    for x in range(q):
        row = jet(x,1)
        for y,c in S.items():
            plus_scalar(row,jet(x^y,0),c)
        rows.append(row)
    return rref(rows,q)[0]


def tensor(a,b):
    return [f.mul(x,y) for x in a for y in b]


def construct():
    # Each row below represents a linear constraint on the bivariate
    # monomial coefficient vector. No common eigenbasis is assumed.
    E0,E1 = residual(S0),residual(S1)
    assert len(E0)==4 and len(E1)==2
    e = [[int(i==j) for i in range(q)] for j in range(q)]
    rows = [tensor(e[i],e[j]) for i,j in points if i+j>D]
    rows += [tensor(v,w) for v in E0 for w in E0]
    rows += [tensor(v,w) for v in E1 for w in e]
    rows += [tensor(v,w) for v in e for w in E1]
    basis = kernel(rows,q*q)
    # Evaluation matrix, stored as an array with one basis function per row.
    vandermonde = [tensor(jet(x,0),jet(y,0)) for x,y in points]
    matrix = [[dot(v,row) for row in vandermonde] for v in basis]
    _,pivots = rref(matrix,q*q)
    assert len(basis)==len(pivots)
    A = [[row[i] for row in matrix] for i in pivots]
    return basis,A,pivots,vandermonde


def encode(params,db):
    basis,A,pivots,V = params
    n = len(basis)
    M,P = rref([row+[v] for row,v in zip(A,db,strict=True)],n)
    assert P==list(range(n))
    coeffs = [0]*(q*q)
    for v,row in zip(basis,M,strict=True):
        plus_scalar(coeffs,v,row[-1])
    table = {pt:dot(row,coeffs) for pt,row in zip(points,V)}
    assert [table[points[i]] for i in pivots]==db
    return coeffs,table


def local(y):
    """Map (Taylor order, uses of E0, uses of E1) to translation coefficient."""
    first = f.power(y,-1) if y else 0
    # Lagrange polynomial at offset y is 1+(X+y)^15. Its quadratic
    # coefficient is y^13 in characteristic two.
    return {(0,0,0):int(y==0),
            (1,0,0):S0.get(y,0),
            (1,1,0):S0.get(y,0)^S1.get(y,0),
            (1,1,1):first^S1.get(y,0),
            (2,0,0):f.power(y,q-3)}


def make_terms():
    """Multiply and truncate the formal markers before inserting slopes."""
    terms = {}
    ignored = [0,0]
    for y,z in points:
        contrib = defaultdict(int)
        for (a,b,c),v in local(y).items():
            for (d,e,g),w in local(z).items():
                if not v or not w or a+d>R:
                    continue
                if b+e>B0:
                    ignored[0]+=1
                    continue
                if c+g>B1:
                    ignored[1]+=1
                    continue
                contrib[a,d]^=f.mul(v,w)
        if any(contrib.values()):
            terms[y,z] = [(a,d,v) for (a,d),v in contrib.items() if v]
    assert min(ignored)>0 and len(terms)<q*q
    return terms,ignored


def recover_jet(x,r,terms,answers):
    out = [0]*(R+1)
    for y,val in zip(terms,answers,strict=True):
        for a,d,c in terms[y]:
            out[a+d]^=f.product((c,val,f.power(r[0],a),f.power(r[1],d)))
    return out


def direct_jet(coeff,x,r):
    out = []
    for j in range(R+1):
        v = 0
        for a in range(j+1):
            row = tensor(jet(x[0],a),jet(x[1],j-a))
            v ^= f.product((dot(row,coeff),f.power(r[0],a),f.power(r[1],j-a)))
        out.append(v)
    return out


def run():
    params = construct()
    n = len(params[0])
    terms,ignored = make_terms()
    print("Dimension, probes per server and deletion counts",n,len(terms),ignored)
    # Invert the univariate Hermite matrix once. There are 30 constraints
    # and degree at most 26, so use the unique polynomial of degree < 30.
    size = labels*(R+1)
    H = [[f.power(t,k-a) if a&k==a else 0 for k in range(size)]
         for t in range(1,labels+1) for a in range(R+1)]
    M,P = rref([list(row)+[int(i==0)] for i,row in enumerate(zip(*H))],size)
    assert len(P)==size
    decoder = [row[-1] for row in M]
    num = zeros = 0
    for trial in range(3):
        db = [rng.randrange(q) for _ in range(n)]
        coeff,table = encode(params,db)
        for i in [0,n-1]+rng.sample(range(n),10):
            u = points[params[2][i]]
            for mask in (u,(0,0),(rng.randrange(q),rng.randrange(q))):
                jets = []
                for t in range(1,labels+1):
                    x = tuple(a^f.mul(t,r) for a,r in zip(u,mask))
                    zeros += int(0 in x)
                    ans = [table[x[0]^y,x[1]^z] for y,z in terms]
                    jet_observed = recover_jet(x,mask,terms,ans)
                    assert jet_observed==direct_jet(coeff,x,mask)
                    jets.extend(jet_observed)
                assert dot(jets,decoder)==db[i]
                num+=1
    print("Retrievals, directly checked jets, nodes containing zero",num,num*labels,zeros)
    print("All two-stage recovery checks passed.")


if __name__=="__main__":
    run()

