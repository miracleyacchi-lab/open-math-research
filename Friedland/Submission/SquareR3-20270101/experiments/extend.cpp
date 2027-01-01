#include <cstdint>
#include <vector>
extern "C" int trace_rows(int n, int r, uint64_t *rows,int *steps){
 int width=(n+63)/64;std::vector<uint64_t*> p;std::vector<int> idx;
 for(int i=0;i<r;i++){
  auto x=rows+i*width;
  for(int k=0;k<(int)p.size();k++){
   int bit=idx[k];
   if((x[bit/64]>>(bit%64))&1){
    auto v=p[k];
    for(int l=0;l<=bit/64;l++)x[l]^=v[l];
   }
  }
  steps[i]=-1;
  for(int j=width-1;j>=0;j--)if(x[j]){
   int b=64*j+63-__builtin_clzll(x[j]);steps[i]=b;
   p.push_back(x);idx.push_back(b);break;
  }
  if((int)p.size()==n)return i+1;
 }
 return 0;
}
