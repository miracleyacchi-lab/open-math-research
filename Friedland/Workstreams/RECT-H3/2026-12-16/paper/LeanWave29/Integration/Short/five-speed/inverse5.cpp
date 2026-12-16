// Optional exact generator acceleration for orbit_five28.py. The output
// itself is never accepted as proof: Lean checks all coefficients.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <vector>
#include <stdexcept>
using namespace std;
using U=uint8_t;
void minus_scaled(U* __restrict__ dst, const U* __restrict__ add,int n) {
  for(int j=0;j<n;j++){
    U y=dst[j]+add[j]; dst[j]=y>=5 ? y-5 : y;
  }
}
int main(int argc,char**argv){
 if(argc!=3)return 2;
 int r=atoi(argv[1]),v=atoi(argv[2]);
 if(r<=0||r>8192||v<r||v>12000)return 3;
 int size=v+r;
 vector<U> A(r*v);
 if(fread(A.data(),1,A.size(),stdin)!=A.size())return 4;
 if(any_of(A.begin(),A.end(),[](U u){return u>=5;}))return 5;
 vector<vector<U>> X(r,vector<U>(size));
 for(int i=0;i<r;++i){copy_n(A.data()+i*v,v,X[i].data());X[i][v+i]=1;}
 vector<vector<U>> table(5, vector<U>(size));
 vector<int> piv;
 const U inv[]={0,1,3,2,4};
 for(int j=0;j<v && (int)piv.size()<r;++j){
  int m=piv.size(),p=m;
  while(p<r&&!X[p][j])++p;
  if(p==r)continue;
  swap(X[m],X[p]);auto& row=X[m];U f=inv[row[j]];
  for(int l=j;l<size;++l)row[l]=row[l]*f%5;
  for(int t=1;t<5;++t)for(int l=j;l<size;++l)table[t][l]=row[l]*(5-t)%5;
  for(int i=0;i<r;++i)if(i!=m&&X[i][j])minus_scaled(X[i].data()+j,table[X[i][j]].data()+j,size-j);
  piv.push_back(j);
 }
 if((int)piv.size()!=r)throw runtime_error("rank defect");
 vector<U> Umat(v*r);
 for(int i=0;i<r;i++)copy_n(X[i].data()+v,r,Umat.data()+piv[i]*r);
 vector<int> totals(r);
 for(int i=0;i<r;i++){
  fill(totals.begin(),totals.end(),0);
  for(int j=0;j<v;j++)if(int u=A[i*v+j])for(int t=0;t<r;t++)
    totals[t]+=u*Umat[j*r+t];
  for(int t=0;t<r;t++)if(totals[t]%5!=(i==t))throw runtime_error("product error");
 }
 if(fwrite(Umat.data(),1,Umat.size(),stdout)!=Umat.size())return 7;
}
