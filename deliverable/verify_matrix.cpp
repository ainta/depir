// Independently recover the error ranks for the q=4096 protocol.
// Build actual 4096 by 4096 matrices on point values and eliminate them.
// No Hasse-weight argument, monomial representation or block split is used.
//
// Build with c++ -O3 -std=c++17 verify_matrix.cpp -o verify_matrix
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
using E = std::uint16_t;
constexpr int n = 64;
constexpr int q = n*n;
constexpr int modulus = 0x1053;
constexpr int order = q-1;
std::array<int, q> dlog;
std::array<E, 2*order> powers;

void require(bool b) {
    if (!b) throw std::runtime_error("matrix check failed");
}

void init() {
    dlog.fill(-1);
    int v = 1;
    for (int k=0; k<order; ++k) {
        require(v>0 && v<q && dlog[v]==-1);
        powers[k]=powers[k+order]=static_cast<E>(v);
        dlog[v]=k;
        v <<= 1;
        if (v>=q) v ^= modulus;
    }
    require(v==1);
}

E mul(E a, E b) {
    return a && b ? powers[dlog[a]+dlog[b]] : 0;
}

E inv(E x) {
    require(x!=0);
    return powers[order-dlog[x]];
}

E root(int i,int h) {
    // Take h successive square roots in GF(2^12).
    E x = powers[(n-1)*i];
    for (int j=0;j<h;++j)
        for (int k=0;k<11;++k)
            x=mul(x,x);
    return x;
}

std::array<E,q> error_on_values(int h) {
    // Lagrange interpolation on the full grid gives D_1 weight 1/y
    // at a nonzero offset y and 0 at offset 0.
    std::array<E,q> row{};
    for (int y=1;y<q;++y) row[y]=inv(y);
    const int count = (1<<h)+1;
    std::vector<E> nodes;
    for (int i=0;i<count;++i) nodes.push_back(root(i,h));
    for (int i=0;i<count;++i) {
        E w=1;
        for (int j=0;j<count;++j) if (i!=j)
            w=mul(w,mul(nodes[j],inv(nodes[i]^nodes[j])));
        // Sum the contributions at the actual grid offsets.
        for (int k=0;k<n-1;++k) {
            E offset=powers[i+(n+1)*k];
            row[offset]^=mul(w,inv(offset));
        }
    }
    return row;
}

// Derive the projective formulas by conjugating the whole polynomial
// first and taking only h squarings after evaluating at a node.
E square_iter(E x,int h) {
    while (h-->0) x=mul(x,x);
    return x;
}

std::array<E,q> projective(int h) {
    constexpr int Q=16;
    constexpr std::array<int,Q> perm={0,1,3,4,12,2,5,6,7,8,9,10,11,13,14,15};
    const int d=1<<(h+1);
    const int k=std::min(d+1,Q);
    E tau=square_iter(2,3-h);
    E v=square_iter(tau,4), z=square_iter(v,4);
    E scale=inv(mul(tau^v,tau^z));
    std::vector<E> nodes;
    for (int i=0;i<k;++i) {
        int j=perm[i];
        E c=j==0 ? 0 : powers[(j-1)*(order/(Q-1))];
        nodes.push_back(square_iter(c,3-h));
    }
    std::array<E,q> row{};
    for (int y=1;y<q;++y) row[y]=inv(y);
    std::array<bool,q> seen{};
    for (int i=0;i<=d;++i) {
        bool infinity=i==k;
        E c=infinity ? 0 : nodes[i];
        E lambda=1;
        for (int j=0;j<k;++j) if (i!=j) {
            lambda=mul(lambda,tau^nodes[j]);
            if (!infinity) lambda=mul(lambda,inv(c^nodes[j]));
        }
        E point=infinity ? scale : mul(scale,mul(c^v,c^z));
        E theta=square_iter(point,h);
        E w=1, generator=powers[order/(Q-1)];
        for (int j=0;j<Q-1;++j) {
            E y=mul(theta,w);
            require(y && lambda && !seen[y]);
            seen[y]=true;
            row[y]^=mul(lambda,inv(w));
            w=mul(w,generator);
        }
        require(w==1);
    }
    return row;
}


int rank_on_values(const std::array<E,q>& first) {
    // Carry out row operations with explicit point-value entries.
    // Each pivot column stores one normalized pivot row in exponent
    // form. Give zero a separate sentinel.
    constexpr int empty = -1;
    std::vector<std::vector<std::int16_t>> pivot(q);
    std::array<E,q> row{};
    int count=0;
    for (int x=0;x<q;++x) {
        for (int y=0;y<q;++y) row[y]=first[x^y];
        for (int pos=0;pos<q;++pos) {
            if (!row[pos]) continue;
            int z=dlog[row[pos]];
            auto& p=pivot[pos];
            if (p.empty()) {
                p.resize(q-pos);
                for (int y=pos;y<q;++y)
                    p[y-pos]=row[y] ? (dlog[row[y]]+order-z)%order : empty;
                ++count;
                break;
            }
            const E* table=powers.data()+z;
            for (int y=pos;y<q;++y) {
                int v=p[y-pos];
                if (v!=empty) row[y]^=table[v];
            }
            require(row[pos]==0);
        }
    }
    return count;
}
}  // namespace

int main() {
    init();
    constexpr std::array<int,6> expected={1024,682,460,308,204,102};
    for (int i=0;i<6;++i) {
        auto row=error_on_values(i);
        int r=rank_on_values(row);
        std::cout << ((1<<i)+1) << " directions, matrix rank " << r << std::endl;
        require(r==expected[i]);
    }
    constexpr std::array<int,4> cubic={1360,1008,722,320};
    for (int i=0;i<4;++i) {
        auto row=projective(i);
        int r=rank_on_values(row);
        std::cout << ((2<<i)+1) << " projective directions, matrix rank " << r << std::endl;
        require(r==cubic[i]);
    }
    std::cout << "All ten full-size point-basis ranks verified.\n";
}

