#!/usr/bin/env python3
"""Check the interpolation step of Section 8.4, assuming exact product calls.

Work over a genuine extension, interpolate the untruncated polynomial on the
restricted list, and compare with both a marker expansion and direct jets.
This is not an implementation of Li's private evaluation protocol.
"""
from random import Random

from check_additive import Field
from test_flag import (f,q,points,jet,make_flag,address_list,transform,
                       product_matrix,direct_jet)

K = Field(0x11d)
root = next(x for x in range(2,K.q) if (K.power(x,4)^x^1)==0)
embed = [K.sum(K.power(root,i) for i in range(4) if (v>>i)&1)
         for v in range(q)]
assert len(set(embed))==q
for a,b in points:
    assert embed[a^b]==embed[a]^embed[b]
    assert embed[f.mul(a,b)]==K.mul(embed[a],embed[b])


def transpose(matrix):
    return list(zip(*matrix))


def dotK(A,B):
    return K.sum(K.mul(a,b) for a,b in zip(A,B,strict=True))


def matmul(A,B):
    columns = transpose(B)
    return [[dotK(row,col) for col in columns] for row in A]


def interpolation(nodes):
    """Matrix taking evaluations at nodes to coefficients, low degree first."""
    columns = []
    for x in nodes:
        p = [1]
        for y in nodes:
            if y==x:
                continue
            den = K.power(x^y,-1)
            p = [K.mul(den,a^K.mul(y,b)) for a,b in zip([0]+p,p+[0])]
        columns.append(p)
    inv = transpose(columns)
    V = [[K.power(x,j) for j in range(len(nodes))] for x in nodes]
    assert matmul(inv,V)==[[int(x==y) for x in nodes] for y in nodes]
    return inv


Zgrid = list(range(5))
Cgrid = list(range(19))
Zi,Ci = interpolation(Zgrid),interpolation(Cgrid)
assert any(c not in embed for c in Cgrid)


def private_product_oracle(words,left,right):
    # Exact value that the two-party protocol must deliver at one grid point.
    return K.sum(K.mul(t,K.mul(left[y],right[z])) for y,z,t in words)


def reconstruct(table,x,mask,addresses,moves,cap):
    words = [(y,z,embed[table[x[0]^y,x[1]^z]]) for y,z in addresses]
    def local(r,Z,C):
        t = K.mul(embed[r],Z)
        tpow = [K.power(t,a) for a in range(3)]
        cpow = [K.power(C,d) for d in range(10)]
        return [K.sum(K.product((tpow[a],cpow[d],embed[v]))
                      for a,d,v in moves[y]) for y in range(q)]
    values = [[private_product_oracle(words,local(mask[0],Z,C),local(mask[1],Z,C))
               for C in Cgrid] for Z in Zgrid]
    coeff = matmul(matmul(Zi,values),transpose(Ci))
    assert all(v in embed for row in coeff for v in row)
    recovered = [embed.index(K.sum(row[:cap+1])) for row in coeff[:3]]
    naive = [embed.index(K.sum(row)) for row in coeff[:3]]
    return recovered,naive


def run(first,W):
    rng = Random(52432+first+W)
    basis,cost,moves = make_flag(first)
    B = transpose(basis)
    V = [jet(x,0) for x in range(q)]
    A = product_matrix(V,B)
    cap = W+max(2,1 if first==2 else 5)
    addresses,_ = address_list(moves,cap)
    assert 0<len(addresses)<q*q and cap<18
    wrong = checked = 0
    for _ in range(3):
        allowed = [rng.randrange(q) if cost[i]+cost[j]<=W else 0
                   for i,j in points]
        table = dict(zip(points,transform(A,allowed)))
        coeff = transform(B,allowed)
        for mask in [(0,0),(1,0),(0,3),(2,8),rng.choice(points),rng.choice(points)]:
            x = rng.choice(points)
            jets,naive = reconstruct(table,x,mask,addresses,moves,cap)
            direct = direct_jet(coeff,x,mask)
            marker = [0]*3
            for (y,z),terms in addresses.items():
                v = table[x[0]^y,x[1]^z]
                for a,b,c in terms:
                    marker[a+b] ^= f.product([v,c,f.power(mask[0],a),f.power(mask[1],b)])
            assert jets==direct==marker
            wrong += int(naive!=direct)
            checked+=1
    print(f'  First level={first}, budget={W}, probes={len(addresses)}, '
          f'jets={checked}, incorrect with untruncated prices={wrong}')
    return checked,wrong


if __name__=='__main__':
    results = [run(*config) for config in [(1,6),(2,6),(2,10),(1,10)]]
    assert sum(w for n,w in results)>0
    print(f'Checked {sum(n for n,w in results)} jets over F16 via '
          f'{sum(n for n,w in results)*len(Cgrid)*len(Zgrid)} evaluations in F256.')
    print('Interpolation check passed.')

