#include <cstdint>
#include <cstring>
#include <vector>
extern "C" int rank_rows(int n, int r, uint64_t *rows){
 int width=(n+63)/64;std::vector<uint64_t*> p(n);int dim=0;
 for(int i=0;i<r;++i){
 auto x=rows+i*width;
 for(int j=width-1;j>=0;--j){
 while(x[j]){
 int k=64*j+63-__builtin_clzll(x[j]);auto v=p[k];
 if(!v){p[k]=x;++dim;goto next;}
 for(int l=0;l<=j;l++)x[l]^=v[l];
 }}
 next:if(dim==n)break;
 }
 return dim;
}
