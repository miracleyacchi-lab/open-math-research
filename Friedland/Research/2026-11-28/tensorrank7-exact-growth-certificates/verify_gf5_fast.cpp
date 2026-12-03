#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
static const U NIBBLE_MASK=0x1111111111111111ULL;
inline U add5(U a,U b){
 U s=a+b;
 U b0=s&NIBBLE_MASK,b1=(s>>1)&NIBBLE_MASK,b2=(s>>2)&NIBBLE_MASK,b3=(s>>3)&NIBBLE_MASK;
 U carry=b3|(b2&(b0|b1));
 return s-5*carry;
}
inline U mul5(U x,int c){
 if(c==0)return 0; if(c==1)return x;
 U x2=add5(x,x);
 if(c==2)return x2; if(c==3)return add5(x2,x);if(c==4)return add5(x2,x2);
 throw runtime_error("coefficient outside GF5");
}
struct Basis{ vector<U> mult[5]; };
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 for(int a=0;a<5;a++)for(int b=0;b<5;b++){
  U x=0,y=0; for(int q=0;q<16;q++){x|=U(a)<<(4*q); y|=U(b)<<(4*q);}
  U z=add5(x,y);for(int q=0;q<16;q++)if(((z>>(4*q))&15)!=(U)((a+b)%5))return cerr<<"ADD TEST FAIL\n",2;
  for(int c=0;c<5;c++){z=mul5(x,c);for(int q=0;q<16;q++)if(((z>>(4*q))&15)!=(U)((a*c)%5))return cerr<<"MULT TEST FAIL\n",3;}
 }
 int A,M,R;cin>>A>>M>>R;
 if(!cin||A!=7||M<28||M>29||R<80||R>100)return 4;
 vector<vector<int>> X(R,vector<int>(A)),Y(R,vector<int>(M)),Z(R,vector<int>(M));
 for(int t=0;t<R;t++){
  for(int& i:X[t])cin>>i;
  for(int& i:Y[t])cin>>i;
  for(int& i:Z[t])cin>>i;
 }
 for(auto& rows:{X,Y,Z})for(auto& row:rows)for(int v:row)if(v<0||v>4)return 5;
 const int ROWS=A*M*M,COLS=R*(A+2*M),WORDS=(ROWS+15)/16;
 vector<unique_ptr<Basis>> basis(ROWS);
 const int INV[5]={0,1,3,2,4};
 vector<U> col(WORDS);
 int rank=0,processed=0;
 auto add_col=[&](){
  processed++;
  for(int wi=WORDS-1;wi>=0;wi--)while(col[wi]){
   int slot=(63-__builtin_clzll(col[wi]))/4;
   int pivot=wi*16+slot;
   int lead=(col[wi]>>(4*slot))&15;
   if(lead<1||lead>4||pivot>=ROWS)throw runtime_error("bad pivot");
   if(!basis[pivot]){
    basis[pivot]=make_unique<Basis>();
    auto& bp=*basis[pivot];
    vector<U> norm(wi+1);
    for(int z=0;z<=wi;z++)norm[z]=mul5(col[z],INV[lead]);
    for(int fac=1;fac<5;fac++){
      bp.mult[fac].resize(wi+1);
      for(int z=0;z<=wi;z++)bp.mult[fac][z]=mul5(norm[z],fac);
    }
    rank++;return;
   }
   auto &right=basis[pivot]->mult[5-lead];
   for(int z=0;z<=wi;z++)col[z]=add5(col[z],right[z]);
  }
 };
 auto clear=[&](){fill(col.begin(),col.end(),0);};
 auto put=[&](int row,int val){if(val)col[row/16]|=U(val)<<(4*(row%16));};
 for(int t=0;t<R;t++){
  for(int ii=0;ii<A;ii++){
   clear();for(int j=0;j<M;j++)for(int k=0;k<M;k++)put((ii*M+j)*M+k,Y[t][j]*Z[t][k]%5);
   add_col();
  }
  for(int jj=0;jj<M;jj++){
   clear();for(int i=0;i<A;i++)for(int k=0;k<M;k++)put((i*M+jj)*M+k,X[t][i]*Z[t][k]%5);
   add_col();
  }
  for(int kk=0;kk<M;kk++){
   clear();for(int i=0;i<A;i++)for(int j=0;j<M;j++)put((i*M+j)*M+kk,X[t][i]*Y[t][j]%5);
   add_col();
  }
  if((t+1)%10==0||t==R-1)cerr<<"processed="<<processed<<" rank="<<rank<<"/"<<ROWS<<"\n";
 }
 if(processed!=COLS) return 6;
 cout<<"VERIFIED GF5 full row rank "<<rank<<"/"<<ROWS<<" cols="<<COLS<<"\n";
 if(rank!=ROWS)return 7;
}
