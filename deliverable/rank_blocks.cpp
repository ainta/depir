// Sparse elimination of Hasse error matrices in characteristic two.
// Input records: modulus (decimal), step, and the (q-1)/step coefficients
// of D_{1 + step*e}, in increasing e. Output one matrix rank per line.
// This helper is for the extra numerical case with q=262144.
// Compile with c++ -O3 -std=c++17 rank_blocks.cpp -o rank_blocks
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>

namespace {
using Pivot = std::vector<std::pair<int,int>>;
void require(bool condition) {
    if (!condition) throw std::runtime_error("invalid field or elimination record");
}

class BinaryField {
public:
    const int q, n;
    std::vector<int> logs, powers;

    static int cardinality(int modulus) {
        require(2 < modulus && modulus < (1<<21));
        int x=1;
        while (2*x <= modulus) x*=2;
        return x;
    }

    explicit BinaryField(int modulus)
        : q(cardinality(modulus)), n(q-1), logs(q,-1), powers(2*n) {
        int v=1;
        for(int i=0;i<n;++i) {
            require(v>0 && v<q && logs[v]==-1);
            logs[v]=i;
            powers[i]=powers[n+i]=v;
            v<<=1;
            if(v>=q) v^=modulus;
        }
        require(v==1);
    }
};

int rank(const BinaryField& f, int step, const std::vector<int>& C) {
    const int length=f.n/step;
    int count=0;
    for (int r=0;r<step;++r) {
        // Input exponent k=i*step+r, output exponent j*step+r-1.
        // At r=0 the final input is q-1 and outputs begin with j=1.
        const int low=r ? 0 : 1;
        const int last=r ? length-1 : length;
        std::vector<Pivot> basis(length+1);
        std::vector<int> row(length+1);
        for(int i=0;i<=last;++i) {
            const int k=i*step+r;
            for(int j=low;j<=i;++j) {
                const int order=(i-j)*step+1;
                row[j]=((order&k)==order) ? C[i-j] : 0;
            }
            // Each pivot is stored sparsely as logarithms after
            // normalization. All entries in columns above i are zero.
            for(int j=i;j>=low;--j) {
                if(!row[j]) continue;
                const int e=f.logs[row[j]];
                auto& p=basis[j];
                if(p.empty()) {
                    ++count;
                    for(int a=j;a>=low;--a) if(row[a]) {
                        int v=f.logs[row[a]]-e;
                        if(v<0) v+=f.n;
                        p.emplace_back(a,v);
                    }
                    break;
                }
                const auto* table=f.powers.data()+e;
                for(auto [a,v]:p) row[a]^=table[v];
                require(row[j]==0);
            }
        }
    }
    return count;
}
}  // namespace

int main() {
    int modulus,step;
    while(std::cin>>modulus>>step) {
        const BinaryField f(modulus);
        require(step>1 && f.n%step==0);
        std::vector<int> C(f.n/step);
        for(auto& c:C) {
            require(bool(std::cin>>c));
            require(c>=0 && c<f.q);
        }
        std::cout<<rank(f,step,C)<<std::endl;
    }
    return 0;
}
