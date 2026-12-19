#!/usr/bin/env python3
"""A toy seven-server bit-retrieval demo, with packed storage and raw tails.

This deliberately tiny instance illustrates the transformation to bit strings,
independent masks between chunks and common query prefixes within chunks.
Caps are chosen to fit the small sizes here. They do not give sub-square-root
performance for these lengths. Use Python 3.10+ and run without -O.
"""
from itertools import chain
from random import Random
from secrets import randbelow
from depir import Block
from encoding import Grid, PointIndex

P = 7
K = 9
INPUT = (P**K).bit_length()-1     # 25 input bits -> nine base-seven digits
STORED = (P**K-1).bit_length()    # nine field elements -> 26 stored bits
DIM = 3
RAW = 11
PARAMETERS = [(3,14,2), (2,10,2)]


def digits(a):
    return [(a//(P**i))%P for i in range(K)]


def pack(values):
    assert len(values)<=K and all(0<=v<P for v in values)
    return sum(v*P**i for i,v in enumerate(values))


class Layout:
    def __init__(self, settings=PARAMETERS):
        self.blocks = [Block(P,2,3,*params) for params in settings]
        self.ix = [PointIndex([(k,int(k in b.bad)) for k in range(b.N)],b.m,b.D,b.B)
                   for b in self.blocks]
        self.capacity = [a.size//K*INPUT for a in self.ix]
        self.chunk = sum(self.capacity) + RAW
        self.n = P*self.chunk
        self.used = sum((len(b.grid)+K-1)//K*STORED for b in self.blocks) + RAW
        assert self.used*(P-1) <= self.n
        self.encoder = Grid(P,self.blocks[0].g,self.blocks[0].N)

    @staticmethod
    def label(server, chunk):
        # Physical servers are numbered 0,...,6. These labels are nonzero
        # on exactly the six servers that store the chunk.
        return (server-chunk)%P

    def preprocess_chunk(self, bits):
        out = []
        for b,ix,cap in zip(self.blocks,self.ix,self.capacity):
            data = list(chain.from_iterable(digits((bits>>j) % (1<<INPUT))
                                           for j in range(0,cap,INPUT)))
            data.extend([0]*(ix.size-len(data)))
            table = self.encoder.encode(b.exps, b.rows, data)
            ordered = list(table.values())  # lexicographic by row ordinal
            out.append(tuple(pack(ordered[j:j+K]) for j in range(0,len(ordered),K)))
            bits >>= cap
        assert 0<=bits < 1<<RAW
        return tuple(out),bits

    def preprocess(self, db):
        assert 0<=db<1<<self.n
        chunks = [self.preprocess_chunk((db>>(c*self.chunk))%(1<<self.chunk)) for c in range(P)]
        return [{c:pieces for c,pieces in enumerate(chunks) if c!=server}
                for server in range(P)]

    def request(self, i):
        """Return private client data and lifted targets for all chunks."""
        if not 0<=i<self.n:
            raise IndexError(i)
        chunk,off = divmod(i,self.chunk)
        U = {(c,j):(1,)*DIM for c in range(P) for j in range(K)}
        for h,(b,ix,cap) in enumerate(zip(self.blocks,self.ix,self.capacity)):
            if off<cap:
                group,bit = divmod(off,INPUT)
                for j in range(K):
                    row = ix.unrank(group*K+j)
                    u = tuple(b.root[b.group[r]] for r in row)
                    U[chunk,j] = u+(1,)*(DIM-b.m)
                return (chunk,h,bit),U
            off -= cap
        return (chunk,None,off),U

    @staticmethod
    def masks(draw=randbelow):
        return {(c,j):tuple(draw(P) for _ in range(DIM)) for c in range(P) for j in range(K)}

    def message(self, server, U, masks):
        return {z:tuple((u+self.label(server,z[0])*v)%P for u,v in zip(U[z],masks[z]))
                for z in U if server!=z[0]}

    @staticmethod
    def read(words, b, y):
        """Read the entire packed group containing address y."""
        pos = 0
        for a in y:
            pos = pos*b.N + b.group.index(a)
        return words[pos//K]

    def reply(self, store, message):
        replies = {}
        for c,(pieces,raw) in store.items():
            replies[c,None] = raw
            for h,(b,words) in enumerate(zip(self.blocks,pieces)):
                for j in range(K):
                    x = message[c,j][:b.m]
                    replies[c,h,j] = tuple(self.read(words,b,y) for y in b.addresses(x))
        return replies

    def decode(self, target, masks, messages, replies):
        c,h,bit = target
        if h is None:
            return (replies[(c+1)%P][c,None]>>bit)&1
        b = self.blocks[h]
        values = []
        for j in range(K):
            queries,answers = {},{}
            for server in range(P):
                if server == c:
                    continue
                t = self.label(server,c)
                x = messages[server][c,j][:b.m]
                queries[t] = x
                ans = []
                for y,word in zip(b.addresses(x),replies[server][c,h,j],strict=True):
                    pos = 0
                    for a in y:
                        pos = pos*b.N+b.group.index(a)
                    ans.append(digits(word)[pos%K])
                answers[t] = ans
            values.append(b.reconstruct(queries,answers,masks[c,j][:b.m]))
        return (pack(values)>>bit)&1

    def retrieve(self, stores, i, masks=None):
        target,U = self.request(i)
        if masks is None:
            masks = self.masks()
        messages = [self.message(server,U,masks) for server in range(P)]
        replies = [self.reply(store,msg) for store,msg in zip(stores,messages)]
        return self.decode(target,masks,messages,replies)

    def coupled(self, server, U, V, masks):
        """Permutation of uniform masks taking target U to V for one server."""
        out = {}
        for z in masks:
            t = self.label(server,z[0])
            if t==0:
                out[z] = masks[z]
            else:
                inv = pow(t,-1,P)
                out[z] = tuple((r+(u-v)*inv)%P for u,v,r in zip(U[z],V[z],masks[z]))
        return out


if __name__ == "__main__":
    L = Layout()
    rng = Random(20261219)
    db = rng.getrandbits(L.n)
    stores = L.preprocess(db)
    print(f"{L.n} input bits, {P} servers, {(P-1)*L.used} stored bits at each server")
    print(f"Each chunk holds {L.capacity[0]} and {L.capacity[1]} encoded input bits and {RAW} raw bits.")
    for i in (0,L.capacity[0],2*L.chunk-1,L.n-1):
        bit = L.retrieve(stores,i)
        print(f"Retrieved bit {i} = {bit} (expected {(db>>i)&1})")
        assert bit == ((db>>i)&1)
    print("All bit requests succeeded.")

