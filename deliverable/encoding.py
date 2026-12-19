"""The point-unranking algorithm and full-grid transforms from the paper.

All arrays hold prime-field elements as integers. A row (r1, ..., rm)
denotes the point (g**r1, ..., g**rm). These routines are independent of
the naive interpolation oracle in depir.py. Python 3.10+.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from depir import invert


class PointIndex:
    """Unrank an information point using only two additive statistics.

    stats[k] = (lambda(k), eta(k)). No grid, coefficient or selected point
    list is constructed.
    """
    def __init__(self, stats, m, degree, corrections):
        self.m = m
        self.stats = Counter(stats)
        self.N = sum(self.stats.values())
        self.counts = [Counter({(0,0):1})]
        for _ in range(m):
            c = Counter()
            for (a,b), num in self.counts[-1].items():
                for (u,v), mult in self.stats.items():
                    c[a+u,b+v] += num*mult
            self.counts.append(c)
        self.valid = frozenset((a,b) for a,b in self.counts[m] if a<=degree and b<=corrections)
        self.size = sum(self.counts[m][z] for z in self.valid)

    def unrank(self, i):
        if not 0<=i<self.size:
            raise IndexError(i)
        result = []
        valid = self.valid
        for m in range(self.m-1,-1,-1):
            count = self.counts[m]
            lengths = {z:sum(num for (a,b),num in self.stats.items()
                             if (z[0]+a,z[1]+b) in valid) for z in count}
            # Group tails by fiber length, then use a suffix sum for |J_r|.
            totals = [0]*(self.N+1)
            for z,t in lengths.items():
                totals[t] += count[z]
            left = sum(totals)
            for r in range(self.N):
                left -= totals[r]
                if i < left:
                    result.append(r)
                    valid = {z for z,t in lengths.items() if t>r}
                    break
                i -= left
            else:
                raise AssertionError("ordinal outside the predicted fiber")
        assert i == 0
        return tuple(result)


class Grid:
    """Full transform plus restricted interpolation by one-dimensional slices."""
    def __init__(self, p, g, N):
        self.p, self.g, self.N = p,g,N
        self.M = tuple(tuple(pow(g,r*k,p) for k in range(N)) for r in range(N))
        assert len(set(self.M[1])) == N and pow(g,N,p)==1

    @lru_cache(None)
    def inverse(self,powers):
        return invert([[self.M[r][k] for k in powers] for r in range(len(powers))],self.p)

    def evaluate_all(self, coeffs, m):
        """Each step transforms one tensor axis, using zero-filled input."""
        keys = tuple(product(range(self.N),repeat=m))
        values = {z:coeffs.get(z,0) for z in keys}
        for i in range(m):
            out = {}
            for z in keys:
                if z[i]:
                    continue
                row = [z[:i]+(k,)+z[i+1:] for k in range(self.N)]
                v = [values[u] for u in row]
                for r,u in enumerate(row):
                    out[u] = sum(x*y for x,y in zip(v,self.M[r])) % self.p
            values = out
        return values

    def interpolate(self, exps, values):
        """Input is a dict of row ordinals -> symbols on the information set."""
        assert len(exps)==len(values)
        if not exps:
            return {}
        m = len(exps[0])
        if m == 0:
            return {():values[()]}
        fibers, partial, samples = defaultdict(list), defaultdict(dict), defaultdict(list)
        for z in exps:
            fibers[z[1:]].append(z[0])
        for row,v in values.items():
            partial[row[0]][row[1:]] = v
        solved = {}
        for r in range(max(map(len,fibers.values()))):
            tails = tuple(v for v,ks in fibers.items() if len(ks)>r)
            # Contribution of every fiber already solved at this stage.
            known = defaultdict(int)
            for z,v in solved.items():
                known[z[1:]] += v*self.M[r][z[0]]
            grid = self.evaluate_all(known,m-1)
            residual = {z:(v-grid[z])%self.p for z,v in partial[r].items()}
            coeff = self.interpolate(tails,residual)
            for z,v in coeff.items():
                samples[z].append(v)
                if len(fibers[z])==r+1:
                    powers = tuple(sorted(fibers[z]))
                    for k,row in zip(powers,self.inverse(powers)):
                        solved[(k,)+z] = sum(x*y for x,y in zip(row,samples[z]))%self.p
        assert len(solved)==len(exps)
        return solved

    def encode(self, exps, rows, data):
        values = dict(zip(rows,data,strict=True))
        coeffs = self.interpolate(exps,values)
        table = self.evaluate_all(coeffs,len(exps[0]))
        assert all(table[z]==v for z,v in values.items())
        return table

