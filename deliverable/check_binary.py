#!/usr/bin/env python3
"""Whole one-coordinate Fourier check in the binary fields used in the paper.

The input is the parity of each integer lift, with no assumption about spectral
support. We compute every coefficient by CRT-factorized discrete transforms.
No external packages. This does not instantiate an exponential-length grid.
"""
from check_bounds import coefficient_table


class BinaryField:
    """F_2[X] / (modulus), where the residue of X is primitive."""
    def __init__(self, modulus):
        self.q = q = 1 << (modulus.bit_length()-1)
        self.n = q-1
        log = [-1]*q
        powers = []
        v = 1
        for j in range(q-1):
            # Every nonzero field element must be reached once. This also
            # verifies that every nonzero residue is a unit in this ring.
            assert 0 < v < q and log[v] == -1
            log[v] = j
            powers.append(v)
            v <<= 1
            if v & q:
                v ^= modulus
        assert v == 1 and min(log[1:]) >= 0
        self.log = log
        self.powers = powers*2

    def transform(self, x):
        """Negative-exponent DFT. The odd transform length equals 1 in F_2."""
        n = len(x)
        assert self.n % n == 0
        stride = self.n//n
        terms = [(j,self.log[a]) for j,a in enumerate(x) if a]
        P = self.powers
        result = []
        for frequency in range(n):
            s = 0
            steps = [stride*((-frequency*j) % n) for j in range(n)]
            for j,t in terms:
                s ^= P[steps[j]+t]
            result.append(s)
        return result

    def transform2(self, values, a, b):
        """Input k=b*i+a*j. Output frequency e is indexed by (e mod a,e mod b)."""
        assert a*b == self.n == len(values)
        rows = [self.transform([values[(b*i+a*j) % self.n] for j in range(b)])
                for i in range(a)]
        cols = [self.transform(col) for col in zip(*rows)]
        return [cols[t % b][t % a] for t in range(self.n)]

    def true_first(self, j):
        """Exact DFT of k mod 2. Use the finite geometric-series derivative."""
        if j == 0:
            return ((self.n-1)//2) & 1
        v = self.powers[self.n-j] ^ 1
        return self.powers[self.n - self.log[v]]


def certify(modulus, a, b):
    field = BinaryField(modulus)
    n = field.n
    assert a*b == n
    lifts = coefficient_table(a,b)
    ordinary = [k & 1 for k in lifts]
    bad = {i for i,k in enumerate(lifts) if i != k}
    assert bad == {i for i,v in enumerate(ordinary) if v != i % 2}
    approx = field.transform2(ordinary,a,b)
    true = field.transform2([k % 2 for k in range(n)],a,b)
    # Independent closed form for the full derivative spectrum.
    assert all(val == field.true_first(i) for i,val in enumerate(true))
    allowed = {i for i in range(n) if i % a == 0 or i % b == 0}
    assert len(allowed) == a+b-1
    assert all(val == 0 or i in allowed for i,val in enumerate(approx))
    # Reconstruction of the ordinary sequence from only allowed frequencies.
    chosen = [(i,field.log[approx[i]]) for i in allowed if approx[i]]
    P = field.powers
    for k,expected in enumerate(ordinary):
        v = 0
        for i,offset in chosen:
            v ^= P[(i*k % n)+offset]
        assert v == expected
    print(f'GF(2^{n.bit_length()}), modulus {modulus:#x}, N={n}, '
          f'bad={len(bad)}, allowed={len(allowed)}, nonzero={len(chosen)}',flush=True)


if __name__ == '__main__':
    certify(0x13,3,5)
    certify(0x402b,127,129)
    certify(0x1002d,255,257)
    print('Every Fourier coefficient and every one-coordinate exponent checked.')

