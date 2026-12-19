// Ordinary finite-field rank of the time-expanded operator in the
// determinant estimate. The jth coefficient of a polynomial matrix
// at an input of delay i contributes to output slot j-i when j>i.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>

namespace {
using std::vector;
using Cell = std::uint16_t;
using Row = vector<std::pair<int,int>>;
void check(bool ok) {
  if (!ok) throw std::runtime_error("invalid field or time expansion");
}

int solve(int modulus, int step, int levels) {
  int q=1;
  while(2*q<=modulus) q*=2;
  int n=q-1;
  check(4<=q && q<=32768 && step>1 && n%step==0 && levels>0 && levels<=20);
  vector<int> logs(q,-1);
  vector<Cell> exp(2*n);
  int z=1;
  for (int i=0;i<n;i++) {
    check(z && logs[z]==-1);
    exp[i]=exp[i+n]=Cell(z);
    logs[z]=i;
    z*=2;
    if(z>=q) z^=modulus;
  }
  check(z==1);
  int width=n/step;
  vector<int> prices(levels);
  vector<vector<int>> E(levels+1,vector<int>(width));
  for(int l=0;l<levels;l++){
    std::cin>>prices[l];
    check(prices[l]>0 && prices[l]<=200 && (!l || prices[l]>=prices[l-1]));
    for(auto& y:E[l]){
      std::cin>>y;
      check(std::cin && y>=0 && y<q);
    }
  }
  const int D=prices.back(), W=(width+1)*D;
  int total=0;
  for(int r=0;r<step;r++){
    // Rows grouped by input monomial. The output exponent is in
    // the preceding residue class. The degree-zero coefficient supplies
    // no positive output slots, independent of the input delay.
    vector<Row> pivots(W);
    vector<Cell> v(W);
    for(int k=r;k<q;k+=step){
      vector<Row> contributions(levels);
      // Submasks are precisely the nonzero binomial coefficients.
      for(int a=k;a>0;a=(a-1)&k){
        if(a%step!=1) continue;
        int j=(k-a)/step, e=(a-1)/step;
        for(int l=0;l<levels;l++){
          int c=E[l][e]^E[l+1][e];
          if(c) contributions[l].emplace_back(j,c);
        }
      }
      for(int i=0;i<D;i++){
        std::fill(v.begin(),v.end(),0);
        int hi=-1;
        for(int l=levels-1;l>=0 && prices[l]>i;--l){
          const int pos=(prices[l]-i-1)*(width+1);
          for(auto [j,c]:contributions[l]){
            v[pos+j]^=Cell(c);
            hi=std::max(hi,pos+j);
          }
        }
        for(int u=hi;u>=0;--u){
          if(!v[u]) continue;
          auto &p=pivots[u];
          int loga=logs[v[u]];
          if(p.empty()){
            total++;
            for(int j=u;j>=0;j--) if(v[j]){
              int e=logs[v[j]]-loga;
              p.emplace_back(j,e<0?e+n:e);
            }
            break;
          }
          const auto* mult=exp.data()+loga;
          for(auto [j,h]:p) v[j]^=mult[h];
          check(!v[u]);
        }
      }
    }
  }
  return total;
}
}

int main(){
  int mod,step,L;
  while(std::cin>>mod>>step>>L) std::cout<<solve(mod,step,L)<<std::endl;
  return 0;
}

