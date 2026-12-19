#!/usr/bin/env python3
"""Cross-check encoding, unranking, the bit wrapper and joint query privacy."""
from itertools import product
from random import Random
from depir import Block
from encoding import Grid, PointIndex
from demo import Layout, P, INPUT, RAW, STORED, K

rng = Random(20261219)


def exercise_interpolation():
    tested = rows = 0
    for params in [(7,2,3,3,10,1),(13,2,3,2,7,1),(13,3,4,2,19,0),(31,5,6,1,26,1)]:
        b = Block(*params)
        grid = Grid(b.p,b.g,b.N)
        for l in range(22):
            # The first case is the two-factor block; the rest use
            # nonmonotone lifts and arbitrary nonnegative statistics.
            if not l:
                stats = [(k,int(k in b.bad)) for k in range(b.N)]
                D,B = b.D,b.B
            else:
                stats = [(k+b.N*rng.randrange(4),rng.randrange(6)) for k in range(b.N)]
                D,B = rng.randrange(4*b.N*b.m+1),rng.randrange(5*b.m+1)
            ix = PointIndex(stats,b.m,D,B)
            I = tuple(z for z in product(range(b.N),repeat=b.m)
                      if sum(stats[k][0] for k in z)<=D and sum(stats[k][1] for k in z)<=B)
            assert ix.size==len(I)
            row = b.point_set(I) if I else ()
            assert row==tuple(ix.unrank(i) for i in range(ix.size))
            for i in [-1,ix.size]:
                try:
                    ix.unrank(i)
                except IndexError:
                    continue
                raise AssertionError("unrank accepted out-of-range index")
            if ix.size:
                data = [rng.randrange(b.p) for _ in row]
                table = grid.encode(I,row,data)
                coeff = b.interpolate(I,dict(zip(row,data)))
                assert grid.interpolate(I,dict(zip(row,data)))==coeff
                assert list(table.values())==[b.evaluate(coeff,x) for x in b.grid]
                rows += ix.size
            tested += 1
        # Cases with no relationship to the sums of statistics.
        for _ in range(6):
            I = tuple(rng.sample(list(product(range(b.N),repeat=b.m)),len(b.grid)//3))
            row = b.point_set(I)
            data = [rng.randrange(b.p) for _ in row]
            table = grid.encode(I,row,data)
            assert all(table[k]==v for k,v in zip(row,data))
            rows += len(I)
            tested += 1
    return tested,rows


def exercise_wrapper():
    L = Layout()
    db = rng.getrandbits(L.n)
    stores = L.preprocess(db)
    for server,store in enumerate(stores):
        assert set(store)==set(range(P))-{server}
        count = 0
        for blocks,raw in store.values():
            assert 0<=raw<(1<<RAW)
            count += RAW
            for pieces in blocks:
                assert all(0<=w<P**K<=1<<STORED for w in pieces)
                count += len(pieces)*STORED
        assert count == L.used*(P-1) <= L.n
    # Request both endpoint bits in each block and raw tail in every chunk.
    a,b = L.capacity
    indices = [c*L.chunk+r for c in range(P)
               for r in (0, a-1,a,a+b-1,a+b,L.chunk-1)]
    indices += [rng.randrange(L.n) for _ in range(14)]
    pairs = 0
    U = L.request(0)[1]
    for i in indices:
        masks = L.masks(rng.randrange)
        assert L.retrieve(stores,i,masks)==(db>>i)&1
        _,V = L.request(i)
        for server in range(P):
            coupled = L.coupled(server,U,V,masks)
            assert masks == L.coupled(server,V,U,coupled)
            q = L.message(server,U,masks)
            assert q == L.message(server,V,coupled)
            assert len(q)==K*(P-1)
            pairs += 1
        U = V
    # Every ordinal including padding boundaries has the correct target.
    for i in range(L.chunk):
        (c,h,bits),V = L.request(i)
        assert c==0
        if h is None:
            assert bits==i-sum(L.capacity)
            continue
        B = L.blocks[h]
        word,rem = divmod(i-sum(L.capacity[:h]),INPUT)
        assert rem==bits
        for j in range(K):
            row = tuple(pow(v,B.E,P) for v in V[c,j][:B.m])
            assert row==B.targets[word*K+j]
    return len(indices),pairs


if __name__=="__main__":
    print("Interpolation cases and selected rows", *exercise_interpolation(),flush=True)
    print("Packed bit requests and full-message mask couplings",*exercise_wrapper())
    print("All encoding and wrapper checks passed.")

