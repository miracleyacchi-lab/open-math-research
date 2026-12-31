// R112 SINGLE APPROVED KEY CLONE. All preceding historical helper code retained.
// Direct1146/numeric/r5.csv line 4: 13,13,47,112,57,1,1, GF1009.
// SOURCE ONLY V3-helper clone. Deterministic certificate extraction for the one exact pinned
// R112 original M.2/O.2 row, NOT a rank search or broad census.
// Original R.5 1146/numeric/r5.cpp SHA b75ac7f4d39253d3673a82ffb1bd6e2028fd0b27b3a4271f2c02af41ae0410ed.
// Keep original LCG order, selected pivot order, row normalizations, per-length
// state continuation and x>=q skip rule. Use exact per-axpy uint64 modular
// reduction (necessary for P.4 p=1000003), only LCG state wraps in uint32.
// Do not compile/run without parent authorization. Output is a certificate,
// never acceptance until original actual label/field/packed-product Lean checks.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
using U=uint32_t;
using V=std::vector<U>;
using I=std::vector<int>;
using M=std::vector<V>;
static U P;
static U mul(U a,U b){return U(uint64_t(a)*b%P);}
static U addmul(U a,U b,U c){return U((uint64_t(a)+uint64_t(b)*c)%P);}
static U inverse(U a){if(!a)throw std::runtime_error("zero pivot");U z=1,b=a;for(U e=P-2;e;e>>=1,b=mul(b,b))if(e&1)z=mul(z,b);if(mul(z,a)!=1)throw std::runtime_error("inverse failed");return z;}
static void axpy(V&dst,const V&src,U a,int start=0){if(dst.size()!=src.size())throw std::runtime_error("row width");for(int j=start;j<int(dst.size());j++)dst[j]=addmul(dst[j],a,src[j]);}
static void scale(V&v,U a){for(U &x:v)x=mul(x,a);}
template<class T> static void emit(const T&x){std::cout<<x;}
template<class T> static void emit(const std::vector<T>&x){std::cout<<'[';for(size_t j=0;j<x.size();j++){if(j)std::cout<<',';emit(x[j]);}std::cout<<']';}
static void key(const char*k){std::cout<<'"'<<k<<"\":";}
struct Reduction { I rows,piv,free; M inv,R,K; };
// Exact old reduce order. Track only literal row operations; the selected
// original rows are recorded, and the coefficient matrix on those rows is
// the required actual inverse of their original pivot square.
static Reduction reduce(M mat,int n,int required){
 int m=mat.size();Reduction z;M coeff;
 for(int i=0;i<m;i++){
  V&v=mat[i];V w(m);w[i]=1;
  for(int t=0;t<int(z.piv.size());t++){
   int j=z.piv[t];U a=v[j];
   if(a){axpy(v,z.R[t],P-a,j);axpy(w,coeff[t],P-a);}
   if(v[j])throw std::runtime_error("old pivot failed");
  }
  int j=0;while(j<n&&!v[j])j++;
  if(j==n)continue;
  U a=inverse(v[j]);scale(v,a);scale(w,a);
  z.rows.push_back(i);z.piv.push_back(j);z.R.push_back(std::move(v));coeff.push_back(std::move(w));
 }
 if(int(z.piv.size())!=required)throw std::runtime_error("original required rank mismatch");
 for(int i=required-1;i>=0;i--){
  int j=z.piv[i];for(int t=0;t<i;t++){U a=z.R[t][j];if(a){axpy(z.R[t],z.R[i],P-a);axpy(coeff[t],coeff[i],P-a);}}
 }
 std::vector<bool> used(n);for(int j:z.piv)used[j]=true;
 for(int j=0;j<n;j++)if(!used[j])z.free.push_back(j);
 z.K=M(n,V(n-required));z.inv=M(required,V(required));
 for(int t=0;t<required;t++)for(int j=0;j<required;j++)z.inv[t][j]=coeff[t][z.rows[j]];
 for(int h=0;h<int(z.free.size());h++){int j=z.free[h];z.K[j][h]=1;for(int i=0;i<required;i++)z.K[z.piv[i]][h]=(P-z.R[i][j])%P;}
 return z;
}
// K.2/H.1 column-first forward elimination for P.4. The pivot/free basis
// is produced in literal ascending pivot/free column order, unlike the
// historical R.5 C++ discovery-row order. Record original selected rows
// by carrying the unprocessed-row permutation through actual row swaps.
static Reduction reduceColumn(M mat,int n,int required){
 int m=mat.size(),k=0;Reduction z;M coeff(m,V(m));I ids(m);
 for(int i=0;i<m;i++){coeff[i][i]=1;ids[i]=i;}
 for(int j=0;j<n&&k<m;j++){
  int i=k;while(i<m&&!mat[i][j])i++;if(i==m)continue;
  std::swap(mat[i],mat[k]);std::swap(coeff[i],coeff[k]);std::swap(ids[i],ids[k]);
  U v=inverse(mat[k][j]);scale(mat[k],v);scale(coeff[k],v);z.rows.push_back(ids[k]);z.piv.push_back(j);
  for(int t=k+1;t<m;t++){U u=mat[t][j];if(u){axpy(mat[t],mat[k],P-u,j);axpy(coeff[t],coeff[k],P-u);}}
  k++;
 }
 if(k!=required)throw std::runtime_error("K.2 required rank mismatch");
 for(int i=k-1;i>=0;i--){int j=z.piv[i];for(int t=0;t<i;t++){U u=mat[t][j];if(u){axpy(mat[t],mat[i],P-u);axpy(coeff[t],coeff[i],P-u);}}}
 z.R.assign(mat.begin(),mat.begin()+k);std::vector<bool> used(n);for(int j:z.piv)used[j]=true;
 for(int j=0;j<n;j++)if(!used[j])z.free.push_back(j);
 z.K=M(n,V(n-k));z.inv=M(k,V(k));
 for(int t=0;t<k;t++)for(int j=0;j<k;j++)z.inv[t][j]=coeff[t][z.rows[j]];
 for(int h=0;h<int(z.free.size());h++){int j=z.free[h];z.K[j][h]=1;for(int i=0;i<k;i++)z.K[z.piv[i]][h]=(P-z.R[i][j])%P;}
 return z;
}
static Reduction originalReduce(M mat,int n,int rank){return P==1009?reduce(std::move(mat),n,rank):reduceColumn(std::move(mat),n,rank);}
// P.4 §6.164, m=1: T_z=B_z. Use precisely the K.2 kernel
// of the transpose, then transpose its basis into rows. Relating
// this old A to selected physical derivative rows is a product
// certificate only, not a different basis or new rank search.
static M transpose(const M&A){
 if(A.empty()||A[0].empty())throw std::runtime_error("empty transpose");
 M T(A[0].size(),V(A.size()));
 for(int i=0;i<int(A.size());i++)for(int j=0;j<int(A[i].size());j++)T[j][i]=A[i][j];
 return T;
}
static M product(const M&A,const M&B){
 if(A.empty()||B.empty()||A[0].size()!=B.size())throw std::runtime_error("bad product shape");
 M R(A.size(),V(B[0].size()));
 for(int i=0;i<int(A.size());i++)for(int t=0;t<int(B.size());t++)for(int j=0;j<int(B[t].size());j++)R[i][j]=addmul(R[i][j],A[i][t],B[t][j]);
 return R;
}
struct Dedicated { M A,mix; Reduction paper; };
static Dedicated originalDedicated(const Reduction&z,int e,int l,int d){
 if(P==1009)return Dedicated{z.R,z.inv,{}};
 Reduction t=reduceColumn(transpose(z.K),e,d);
 M A=transpose(t.K);
 if(int(A.size())!=l)throw std::runtime_error("old T_z kernel dimension");
 M B(l,V(l));for(int i=0;i<l;i++)for(int j=0;j<l;j++)B[i][j]=A[i][z.piv[j]];
 if(product(B,z.R)!=A)throw std::runtime_error("actual old A not in selected derivative row image");
 return Dedicated{std::move(A),product(B,z.inv),std::move(t)};
}
static void emitRed(const Reduction&z){std::cout<<'{';key("rows");emit(z.rows);std::cout<<',';key("piv");emit(z.piv);std::cout<<',';key("free");emit(z.free);std::cout<<',';key("inv");emit(z.inv);std::cout<<',';key("rref");emit(z.R);std::cout<<',';key("kernel");emit(z.K);std::cout<<'}';}
struct Trace {V orig;std::map<int,U> prior;};
static void traceAxpy(Trace&v,const Trace&w,U a){axpy(v.orig,w.orig,a);for(auto [i,x]:w.prior)v.prior[i]=addmul(v.prior[i],a,x);}
static void traceScale(Trace&v,U a){scale(v.orig,a);for(auto&[i,x]:v.prior)x=mul(x,a);}
struct Pivot {int stage=-1;V row;Trace trace;};
struct Stage {int z,x,y;V gamma;M input;I fresh,prior;M coeff,out;};
static void emitStage(const Stage&s){std::cout<<'{';key("z");emit(s.z);std::cout<<',';key("x");emit(s.x);std::cout<<',';key("y");emit(s.y);std::cout<<',';key("gamma");emit(s.gamma);std::cout<<',';key("input");emit(s.input);std::cout<<',';key("new");emit(s.fresh);std::cout<<',';key("prior");emit(s.prior);std::cout<<',';key("coef");emit(s.coeff);std::cout<<',';key("out");emit(s.out);std::cout<<'}';}
struct Case {
 int a,b,c,r,e,l,d,N,pass,seed;U state;
 U gen(){state=1664525u*state+1013904223u;return 1+(state/16)%(P-1);}
 V sample(int n){V v(n);for(U&x:v)x=gen();return v;}
 std::vector<Reduction> arms;
 std::vector<Dedicated> dedicated;
 void emitTest(int n,int margin){
  int k=(n*d+e-1)/e,q=n-k,size=q*d;
  std::cout<<'{';key("n");emit(n);std::cout<<',';key("k");emit(k);std::cout<<',';key("q");emit(q);std::cout<<',';key("stages");std::cout<<'[';
  if(q){
   std::vector<Pivot> pivots(size);int rank=0;bool first=true;
   for(int z=0;z<k;z++){
    int x=std::max(0,z*l/d-margin),y=std::min(q,((z+1)*l+d-1)/d+margin);
    if(x>=q)continue; // exact old RNG skip, do not generate gamma
    Stage S{z,x,y,sample(q),M(l,V((y-x)*d)),{},{},{},{}};
    for(int i=x;i<y;i++)for(int u=0;u<l;u++)for(int h=0;h<d;h++){
     U v=0;for(int t=0;t<e;t++)v=addmul(v,dedicated[z].A[u][t],arms[k+i].K[t][h]);
     S.input[u][(i-x)*d+h]=mul(v,S.gamma[i]);
    }
    for(int u=0;u<l;u++){
     V row=S.input[u];Trace T{V(l),{}};T.orig[u]=1;
     for(int i=x*d;i<y*d;i++){
      U val=row[i-x*d];if(!val)continue;
      Pivot &p=pivots[i];
      if(p.stage<0){
       U t=inverse(val);p.stage=z;p.row.resize(y*d-i);
       for(int h=i;h<y*d;h++)p.row[h-i]=mul(row[h-x*d],t);
       traceScale(T,t);p.trace=std::move(T);S.fresh.push_back(i);rank++;break;
      }
      if(i+int(p.row.size())>y*d)throw std::runtime_error("prior window not contained");
      for(int h=0;h<int(p.row.size());h++)row[i-x*d+h]=addmul(row[i-x*d+h],P-val,p.row[h]);
      if(p.stage==z)traceAxpy(T,p.trace,P-val);
      else if(p.stage<z)T.prior[i]=addmul(T.prior[i],P-val,1);
      else throw std::runtime_error("later pivot used");
     }
    }
    std::map<int,int> priorSet;
    for(int v:S.fresh)for(auto [j,a]:pivots[v].trace.prior)if(a)priorSet[j]=1;
    for(auto [j,_]:priorSet)S.prior.push_back(j);
    for(int v:S.fresh){
     Pivot&p=pivots[v];V u((y-x)*d),w=p.trace.orig;
     for(int h=0;h<int(p.row.size());h++)u[v-x*d+h]=p.row[h];
     for(int j:S.prior)w.push_back(p.trace.prior[j]);
     S.coeff.push_back(std::move(w));S.out.push_back(std::move(u));
    }
    if(!first)std::cout<<',';first=false;emitStage(S);
   }
   if(rank!=size)throw std::runtime_error("original final pivot count mismatch");
  }
  std::cout<<"]}";
 }
 void run(){
  state=seed;l=a+b-2;d=e-l;N=e/std::gcd(e,d);
  int n0=pass==1?e:r,w0=n0+e,period=pass*N;
  int top=pass==1?std::min(N,r):std::min(r,period+r%period);
  if(!(0<top&&top<=n0&&w0<=a*b&&d>l))throw std::runtime_error("original M.2 instance gate");
  I aa,bb;M X,Y,W;
  for(int i=0;i<w0;i++){aa.push_back((i%b+i/b)%a);bb.push_back(i%b);}
  for(int i=0;i<n0;i++){
   X.push_back(sample(a));Y.push_back(sample(b));V v(w0);
   for(int j=0;j<w0;j++)v[j]=mul(X[i][aa[j]],Y[i][bb[j]]);
   W.push_back(std::move(v));
  }
  Reduction F=originalReduce(W,w0,n0);
  for(int i=0;i<top;i++){
   M D(a+b,V(e));for(int j=0;j<w0;j++){
    axpy(D[aa[j]],F.K[j],Y[i][bb[j]]);axpy(D[a+bb[j]],F.K[j],X[i][aa[j]]);
   }
   arms.push_back(originalReduce(std::move(D),e,l));
  }
  int maxk=(std::min(period,r)*d+e-1)/e;
  int last0=pass==1?r%period:period+r%period;
  if(last0>0&&last0<=r)maxk=std::max(maxk,(last0*d+e-1)/e);
  for(int i=0;i<maxk;i++)dedicated.push_back(originalDedicated(arms[i],e,l,d));
  std::cout<<'{';key("key");emit(I{a,b,c,r,e});std::cout<<',';key("prime");emit(P);std::cout<<',';key("seed");emit(seed);std::cout<<',';key("pass");emit(pass);std::cout<<',';key("Xactive");emit(X);std::cout<<',';key("Yactive");emit(Y);std::cout<<',';key("I_a");emit(aa);std::cout<<',';key("I_b");emit(bb);std::cout<<',';key("radial");emitRed(F);std::cout<<',';key("arms");std::cout<<'[';
  for(int i=0;i<top;i++){if(i)std::cout<<',';emitRed(arms[i]);}std::cout<<"],";key("dedicated");std::cout<<'[';
  for(int i=0;i<maxk;i++){
   if(i)std::cout<<',';
   const auto&z=dedicated[i];std::cout<<'{';key("A");emit(z.A);std::cout<<',';key("mix");emit(z.mix);
   if(P==1000003){std::cout<<',';key("paper");emitRed(z.paper);}
   std::cout<<'}';
  }
  std::cout<<"],";key("tests");std::cout<<'[';
  emitTest(std::min(period,r),pass);
  int last=pass==1?r%period:period+r%period;if(last>0&&last<=r){std::cout<<',';emitTest(last,pass);}
  std::cout<<"]}\n";
 }
};
int main(int argc,char**argv){
 if(!std::getenv("H3_R5_EXTRACT_APPROVED")||std::string(std::getenv("H3_R5_EXTRACT_APPROVED"))!="1"||argc!=2){std::cerr<<"NO RUN WITHOUT EXPLICIT APPROVED SINGLE PINNED KEY\n";return 20;}
 try{
  std::string key=argv[1];if(key=="r112"){P=1009;Case c{13,13,47,112,57,0,0,0,1,1,0,{}, {}};c.run();}
  else throw std::runtime_error("unapproved key");
 }catch(const std::exception&e){std::cerr<<e.what()<<'\n';return 21;}
}
