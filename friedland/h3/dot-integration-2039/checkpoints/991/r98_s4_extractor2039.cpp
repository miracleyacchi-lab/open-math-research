// Exact arithmetic in F_1009. V24, Appendix V.4 (the unreduced table).
#include <algorithm>
#include <cstdlib>
#include <limits>
#include <string>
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
M ker(M A,int n,int expected,V *captured=nullptr){
 V pivot,used;
 int r=rankV(A,n,pivot,used);if(n-r!=expected)throw 1;
 if(captured) *captured=pivot;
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

static void out(int v){cout<<v;}
template<class T> static void out(const vector<T>& v){
 cout<<'[';
 for(size_t j=0;j<v.size();j++){if(j)cout<<',';out(v[j]);}
 cout<<']';
}
template<class T> static void field(const char* n,const T& v,bool first=false){
 if(!first)cout<<',';
 cout<<'"'<<n<<"\":";out(v);
}
static M selectRows(const M&A,const V&p){
 M R;for(int j:p){assert(0<=j&&j<int(A.size()));R.push_back(A[j]);}return R;
}
static M selectCols(const M&A,const V&p){return trans(selectRows(trans(A),p));}
static M labels(const M&A,const V&idx){return selectRows(A,idx);}
static V complement(int n,const V&p){
 V r;
 for(int j=0;j<n;j++)if(find(p.begin(),p.end(),j)==p.end())r.push_back(j);
 return r;
}
static void dump98(int seed,const M&Y,const M&Z,const M&vel,
 const V&M0,const V&K,const V&ell,const V&X,const V&d,
 const vector<V>&ids,const vector<V>&outside,
 const vector<M>&Yg,const vector<M>&Zg,const vector<M>&U,const vector<M>&W,
 const vector<V>&PY,const vector<V>&PZ,const vector<V>&PF,const vector<V>&PO,
 const vector<M>&RawP,const vector<M>&RawQ,const vector<M>&RawF,const vector<M>&RawO,
 const M&Jraw,const V&used){
 assert(a==13&&b==13&&c==33&&r==98&&E==71&&seed==1);
 const M Jact=trans(Jraw);
 assert(Jact.size()==195 && Jact[0].size()==204 && used.size()==195);
 vector<M> iy(a),iz(a),if0(a),io(a),iA(a);
 vector<V> fY(a),fZ(a),fF(a),fO(a),ap(a),af(a);
 for(int g=0;g<a;g++){
  int i=(g+a-1)%a;
  assert(X[g]>0);
  M aY=trans(labels(Y,ids[g]));
  V zlab=ids[g];zlab.insert(zlab.end(),ids[i].begin(),ids[i].end());
  M aZ=trans(labels(Z,zlab));
  assert(int(PY[g].size())==M0[g] && int(PZ[g].size())==M0[g]+M0[i]);
  iy[g]=rightInv(selectRows(aY,PY[g]));
  iz[g]=rightInv(selectRows(aZ,PZ[g]));
  fY[g]=complement(b,PY[g]);fZ[g]=complement(c,PZ[g]);
  assert(int(PF[i].size())==K[g]);
  if0[i]=rightInv(selectCols(RawF[i],PF[i]));
  fF[i]=complement(M0[i],PF[i]);
  M oact=trans(RawO[g]);assert(int(PO[g].size())==int(outside[g].size()));
  io[g]=rightInv(selectRows(oact,PO[g]));fO[g]=complement(K[g]*ell[g],PO[g]);
  ap[i]=ids[g];
  for(int j:PF[i])ap[i].push_back(ids[i][j]);
  for(int j:fF[i])af[i].push_back(ids[i][j]);
  assert(int(ap[i].size())==b && int(af[i].size())==d[i]);
  iA[i]=rightInv(trans(labels(Y,ap[i])));
 }
 const M iJ=rightInv(selectCols(Jact,used));
 cout<<'{';field("params",V{a,b,c,r,E,seed},true);
 field("M",M0);field("K",K);field("ell",ell);field("X",X);field("d",d);
 field("Y",Y);field("Z",Z);field("vel",vel);field("ids",ids);field("outside",outside);
 field("P",RawP);field("Q",RawQ);field("F",RawF);field("Otranspose",RawO);
 field("projY",Yg);field("projZ",Zg);field("U",U);field("Wtranspose",W);
 field("pivotY",PY);field("freeY",fY);field("invY",iy);
 field("pivotZ",PZ);field("freeZ",fZ);field("invZ",iz);
 field("pivotF",PF);field("freeF",fF);field("invF",if0);
 field("pivotO",PO);field("freeO",fO);field("invO",io);
 field("combinedPivotLabels",ap);field("combinedFreeLabels",af);field("invCombinedY",iA);
 field("Jtranspose",Jraw);field("selectedJColumns",used);field("invJ",iJ);
 cout<<"}\n";
}

int attempt(int seed){
 state=seed;
 M Y,Z,vel;
 for(int i=0;i<r;i++)Y.push_back(rnd(b));
 for(int i=0;i<r;i++)Z.push_back(rnd(c));
 for(int i=0;i<r;i++)vel.push_back(rnd(a));
 V M0(a),K(a),ell(a),X(a),d(a);
 vector<V> ids(a),outside(a);
 vector<M> Yg(a),Zg(a),U(a),W(a),Oker(a),Gi(a),Ci(a);
 vector<V> PY(a),PZ(a),PF(a),PO(a);
 vector<M> RawP(a),RawQ(a),RawF(a),RawO(a);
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
  M p=ker(A,b,K[g],&PY[g]),q=ker(B,c,ell[g],&PZ[g]);
  RawP[g]=p;RawQ[g]=q;
  for(int j=0;j<r;j++){Yg[g].push_back(prod(p,Y[j]));Zg[g].push_back(prod(q,Z[j]));}
  M F,O;
  for(int j:ids[i])F.push_back(Yg[g][j]);
  F=trans(F); RawF[i]=F;W[i]=ker(F,M0[i],d[i],&PF[i]);
  for(int k=0;k<a;k++)if(k!=i&&k!=g)for(int j:ids[k]){
   outside[g].push_back(j);O.push_back(outer(Yg[g][j],Zg[g][j]));
  }
  assert(X[g]>0);RawO[g]=O;
  if(X[g]>0)U[g]=ker(O,K[g]*ell[g],X[g],&PO[g]);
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
 M Jraw=J;
 V piv,used;
 int rank=rankV(J,rows,piv,used);
 if(rank!=rows)throw 3;
 dump98(seed,Y,Z,vel,M0,K,ell,X,d,ids,outside,Yg,Zg,U,W,PY,PZ,PF,PO,RawP,RawQ,RawF,RawO,Jraw,used);
 return seed;
}
int main(){
 static_assert(numeric_limits<unsigned int>::digits==32,"exact original LCG");
 const char* gate=getenv("H3_R98_S4_EXTRACT_APPROVED");
 if(!gate||string(gate)!="1"){cerr<<"explicit parent approval required\n";return 2;}
 a=13;b=13;c=33;r=98;E=71;
 for(int i=1;i<P;i++){
  for(int j=1;j<P;j++)if(i*j%P==1){inv[i]=j;break;}
  assert(inv[i]);
 }
 try { return attempt(1)==1 ? 0:3; }
 catch(int failure){cerr<<"original r98 attempt1 failure "<<failure<<"\n";return 4;}
}
