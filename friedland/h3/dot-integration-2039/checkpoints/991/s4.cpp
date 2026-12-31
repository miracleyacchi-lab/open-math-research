// Exact arithmetic in F_1009. V24, Appendix V.4 (the unreduced table).
#include <algorithm>
#include <cassert>
#include <iostream>
#include <fstream>
#include <numeric>
#include <utility>
#include <vector>
using namespace std;
const int P=1009;
using V=vector<int>;
using M=vector<V>;
int inv[P];
int rankV(M &A,int n,V &pivot,V &used){
 V ids(A.size());iota(ids.begin(),ids.end(),0);
 int h=0;
 for(int j=0;j<n;j++){
  int i=h;
  while(i<int(A.size())&&!A[i][j])i++;
  if(i==int(A.size()))continue;
  swap(A[h],A[i]);swap(ids[h],ids[i]);
  used.push_back(ids[h]);pivot.push_back(j);
  const int t=inv[A[h][j]];
  for(int k=j;k<n;k++)A[h][k]=t*A[h][k]%P;
  for(int l=h+1;l<int(A.size());l++)if(A[l][j]){
   int v=P-A[l][j];
   for(int k=j;k<n;k++)A[l][k]=(A[l][k]+v*A[h][k])%P;
  }
  h++;
 }
 return h;
}
M ker(M A,int n,int expected){
 V pivot,used;
 int r=rankV(A,n,pivot,used);if(n-r!=expected)throw 1;
 M B;
 for(int j=0;j<n;j++)if(!binary_search(pivot.begin(),pivot.end(),j)){
  V b(n);b[j]=1;
  for(int k=r-1;k>=0;k--){
   long long total=0;
   for(int u=pivot[k]+1;u<n;u++)total+=(long long)A[k][u]*b[u];
   b[pivot[k]]=(P-total%P)%P;
  }
  B.push_back(b);
 }
 return B;
}
V basis(int n,int i){V v(n);v[i]=1;return v;}
V outer(const V &x,const V &y){
 V z; z.reserve(x.size()*y.size());
 for(auto i:x)for(auto j:y)z.push_back(i*j%P);
 return z;
}
V prod(const M &A,const V &x){
 V v;
 for(const auto &row:A)v.push_back(inner_product(row.begin(),row.end(),x.begin(),0LL)%P);
 return v;
}
V col(const M &A,int j){V v; for(const auto &r:A)v.push_back(r[j]);return v;}
M trans(const M&A){
 if(A.empty())throw 11;
 M B;for(int j=0;j<int(A.front().size());j++)B.push_back(col(A,j));
 return B;
}
M rightInv(M A){
 int m=A.size(),n=A.front().size();
 M T(m,V(2*m));
 for(int i=0;i<m;i++){for(int j=0;j<m;j++)T[i][j]=A[i][j];T[i][i+m]=1;}
 V piv,idx;
 rankV(T,2*m,piv,idx);
 if(piv.back()!=m-1)throw 2;
 M R(n,V(m));
 for(int i=m-1;i>=0;i--)for(int j=0;j<m;j++){
  int x=T[i][m+j];
  for(int h=i+1;h<m;h++)x+=(P-T[i][h])*R[h][j];
  R[i][j]=x%P;
 }
 for(int j=0;j<m;j++)assert(prod(A,col(R,j))==basis(m,j));
 return R;
}
unsigned int state;
V rnd(int n){V x(n);for(int &u:x){state=1664525u*state+1013904223u;u=1+(state/16%1008);}return x;}
int a,b,c,r,E;
int attempt(int seed){
 state=seed;
 M Y,Z,vel;
 for(int i=0;i<r;i++)Y.push_back(rnd(b));
 for(int i=0;i<r;i++)Z.push_back(rnd(c));
 for(int i=0;i<r;i++)vel.push_back(rnd(a));
 V M0(a),K(a),ell(a),X(a),d(a);
 vector<V> ids(a),outside(a);
 vector<M> Yg(a),Zg(a),U(a),W(a),Oker(a),Gi(a),Ci(a);
 int rows=0,cols=0;
 for(int i=0;i<a;i++){
  M0[i]=(i+1)*r/a-i*r/a;K[i]=b-M0[i];
  for(int j=i*r/a;j<(i+1)*r/a;j++)ids[i].push_back(j);
 }
 for(int g=0;g<a;g++){
  int i=(g+a-1)%a;
  ell[g]=c-M0[i]-M0[g];X[g]=K[g]*ell[g]-(r-M0[i]-M0[g]);
  d[i]=M0[i]-K[g];assert(d[i]>=0&&ell[g]>0);
  rows+=max(0,X[g]);cols+=M0[i]*d[i]+max(0,-X[g]);
  M A,B;
  for(int h:ids[g]){A.push_back(Y[h]);B.push_back(Z[h]);}
  for(int h:ids[i])B.push_back(Z[h]);
  M p=ker(A,b,K[g]),q=ker(B,c,ell[g]);
  for(int j=0;j<r;j++){Yg[g].push_back(prod(p,Y[j]));Zg[g].push_back(prod(q,Z[j]));}
  M F,O;
  for(int j:ids[i])F.push_back(Yg[g][j]);
  F=trans(F); W[i]=ker(F,M0[i],d[i]);
  for(int k=0;k<a;k++)if(k!=i&&k!=g)for(int j:ids[k]){
   outside[g].push_back(j);O.push_back(outer(Yg[g][j],Zg[g][j]));
  }
  if(X[g]>0)U[g]=ker(O,K[g]*ell[g],X[g]);
  else{
   Oker[g]=ker(trans(O),int(O.size()),-X[g]);
   if(X[g]<0){
    Gi[i]=rightInv(F);M H=trans(rightInv(B));
    for(int u=0;u<M0[i];u++)Ci[i].push_back(H[M0[g]+u]);
   }
  }
 }
 assert(rows<=cols);
 M J;
 auto addJ=[&](int i,int u,const V&w,V &combined){
  int t=ids[i][u],loc=0;
  for(int g=0;g<a;g++)if(X[g]>0){
   if(g!=i&&g!=(i+1)%a){
    V y(K[g]);
    for(int j=0;j<M0[i];j++)if(u!=j&&w[j]){
     int s=ids[i][j];
     int scalar=(w[j]*(P+vel[s][g]-vel[t][g])%P)*inv[(P+j-u)%P]%P;
     for(int h=0;h<K[g];h++)y[h]+=scalar*Yg[g][s][h];
    }
    for(int &x:y)x%=P;
    V q=prod(U[g],outer(y,Zg[g][t]));
    for(int h=0;h<X[g];h++)combined[loc+h]=(combined[loc+h]+q[h])%P;
   }
   loc+=X[g];
  }
  assert(loc==rows);
 };
 for(int i=0;i<a;i++){
  int f=(i+1)%a;
  for(int u=0;u<M0[i];u++)for(const auto&w:W[i]){V col(rows);addJ(i,u,w,col);J.push_back(col);}
  if(X[f]<0){
   M CfZ;
   for(int h:outside[f])CfZ.push_back(prod(Ci[i],Z[h]));
   for(const auto&lambda:Oker[f]){
    V column(rows);
    for(int u=0;u<M0[i];u++){
     V y(K[f]);
     for(int j=0;j<int(outside[f].size());j++){
      int scalar=lambda[j]*CfZ[j][u]%P;
      for(int h=0;h<K[f];h++)y[h]+=scalar*Yg[f][outside[f][j]][h];
     }
     for(int &x:y)x%=P;
     addJ(i,u,prod(Gi[i],y),column);
    }
    J.push_back(column);
   }
  }
 }
 assert(int(J.size())==cols);
 V piv,used;
 int rank=rankV(J,rows,piv,used);
 if(rank!=rows)throw 3;
 cout<<a<<','<<b<<','<<c<<','<<r<<','<<E<<','<<seed<<','<<rows<<','<<cols<<','<<rank<<endl;
 return seed;
}
int main(){
 for(int i=1;i<P;i++){for(int j=1;j<P;j++)if(i*j%P==1){inv[i]=j;break;}assert(inv[i]);}
 int cnt[4]={};
 cout<<"a,b,c,r,E,seed,rows,cols,rank\n";
 while(scanf("%d,%d,%d,%d,%d",&a,&b,&c,&r,&E)==5)if(a<25){
  int pass=0;
  for(int seed=1;seed<=3;seed++){try{pass=attempt(seed);break;}catch(int failure){if(seed==3)cerr<<"failed "<<a<<","<<b<<","<<c<<","<<r<<" ("<<failure<<")"<<endl;}}
  cnt[pass]++;
 }
 for(int i=0;i<4;i++)cerr<<cnt[i]<<" ";
 cerr<<endl;
}
