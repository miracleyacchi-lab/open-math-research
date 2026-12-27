#include <cstdio>
#include <vector>
#include <cstdint>
#include <algorithm>
#include <cassert>
#include <cstring>
using namespace std;
int main(int argc,char** argv){const int N=5022,M=5043,P=1009;vector<uint16_t> A(N*M),low(N*M);vector<int> order(M),left(M),right(M),inv(P);for(int i=1;i<P;i++)for(int j=1;j<P;j++)if(i*j%P==1){inv[i]=j;break;}
FILE*f=fopen(argv[1],"rb");assert(fread(A.data(),2,N*M,f)==size_t(N*M));fclose(f);
for(int i=0;i<M;i++){order[i]=i;int l=N,r=-1;for(int j=0;j<N;j++)if(A[i*N+j]){l=min(l,j);r=j;}left[i]=l;right[i]=r;}
long long ops=0;int width=0;
for(int j=0;j<N;j++){
 int best=-1;for(int a=j;a<M;a++){int t=order[a];if(left[t]<=j&&j<=right[t]&&A[t*N+j]&&(best<0||right[t]<right[order[best]]))best=a;}
 if(best<0){printf("rank stop %d\n",j);return 3;}
 swap(order[j],order[best]);int p=order[j];auto row=&A[p*N];int end=right[p];int den=inv[row[j]];width=max(width,end-j);low[p*N+j]=1;
 for(int a=j+1;a<M;a++){int t=order[a];if(left[t]>j||right[t]<j)continue;auto u=&A[t*N];int coef=u[j]*den%P;if(!coef)continue;low[t*N+j]=coef;
  for(int h=j;h<=end;h++)u[h]=(int(u[h])+(P-coef)*row[h])%P;
  right[t]=max(right[t],end);left[t]=j+1;ops+=end+1-j;
 }}
printf("genuine all %d pivots nonzero; max forward U span %d; modular multiply/add steps %lld\n",N,width,ops);
FILE*out=fopen(argv[2],"wb");fwrite(order.data(),4,N,out);
for(int j=0;j<N;j++){int i=order[j];auto lo=&low[i*N];int l=j;for(int s=0;s<=j;s++)if(lo[s]){l=s;break;}int h=right[i],sz=j-l+1,su=h-j+1;fwrite(&l,4,1,out);fwrite(&h,4,1,out);fwrite(lo+l,2,sz,out);fwrite(&A[i*N+j],2,su,out);}
fclose(out);
}
