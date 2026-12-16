// Exact orbit-based tangent test for rectangular H3 over a prime field.
// The group acts diagonally, with tensor-coordinate weights equal to the
// mixed-radix index modulo K, hence exactly balanced character blocks.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;
uint64_t state=1;
int perm=0;
uint64_t rand64(){state^=state<<13;state^=state>>7;state^=state<<17;return state;}
struct Shape{int a,b,c,K;};
struct Coord{int i,j,k;};
template<int P> int power(int x,int n){
 int z=1;for(;n;n>>=1,x=x*x%P)if(n&1)z=z*x%P;return z;
}
template<int P> int rank_matrix(vector<vector<int>>& m) {
 const int n=m.size(), v=m[0].size();int t=0;
 for(int i=0;i<v&&t<n;i++){
  int u=t;while(u<n&&!m[u][i])u++;
  if(u==n) continue;
  swap(m[t],m[u]);auto& s=m[t];int r=power<P>(s[i],P-2);
  for(int j=i;j<v;j++)s[j]=s[j]*r%P;
  for(int l=t+1;l<n;l++)if(m[l][i]){
    auto& d=m[l];int f=P-d[i];d[i]=0;
    for(int j=i+1;j<v;j++)d[j]=(d[j]+f*s[j])%P;
  }
  ++t;
 }
 return t;
}
template<int P> bool test(Shape shp, uint64_t seed, bool permute) {
 auto [a,b,c,K]=shp;
 auto L=a+b+c-2,N=a*b*c,R=(N+L-1)/L;
 if((P-1)%K||R%K)throw runtime_error("character/order mismatch");
 for(int j=2;j*j<=P;j++)if(P%j==0)throw runtime_error("field modulus not prime");
 const int S=R/K;
 vector<Coord> groups[K];
 vector<int> xw(a),yw(b),zw(c);
 iota(xw.begin(),xw.end(),0);iota(yw.begin(),yw.end(),0);iota(zw.begin(),zw.end(),0);
 // `permute` changes the label-coordinate layout, not the group weights.
 if(permute){
  state=seed;
  for(auto* v:{&xw,&yw,&zw})for(int i=(int)v->size()-1;i>0;i--)swap((*v)[i],(*v)[rand64()%(i+1)]);
 }
 array<int,3> axes{0,1,2},dims{a,b,c},w{};
 for(int p=0;p<perm;p++)next_permutation(axes.begin(),axes.end());
 int scale=1;for(int e:axes){w[e]=scale;scale*=dims[e];}
 for(int i=0;i<a;i++)for(int j=0;j<b;j++)for(int k=0;k<c;k++)
     groups[(w[0]*xw[i]+w[1]*yw[j]+w[2]*zw[k])%K].push_back({i,j,k});
 state=seed;vector<vector<int>> X(S,vector<int>(a)),Y(S,vector<int>(b)),Z(S,vector<int>(c));
 for(int s=0;s<S;s++){
  for(int& p:X[s])p=rand64()%P;
  for(int& p:Y[s])p=rand64()%P;
  for(int& p:Z[s])p=rand64()%P;
 }
 cout<<a<<"x"<<b<<"x"<<c<<" R="<<R<<" GF("<<P<<") K="<<K<<" seed="<<seed<<" blocks:"<<flush;
 for(int h=0;h<K;h++){
  auto& g=groups[h];int n=g.size();
  vector<vector<int>> mat(S*(a+b+c),vector<int>(n));
  for(int s=0;s<S;s++){
   const auto row=s*(a+b+c);
   for(int u=0;u<n;u++){
    auto [i,j,k]=g[u];
    mat[row+i][u]=Y[s][j]*Z[s][k]%P;
    mat[row+a+j][u]=X[s][i]*Z[s][k]%P;
    mat[row+a+b+k][u]=X[s][i]*Y[s][j]%P;
   }
  }
  auto v=rank_matrix<P>(mat);
  cout<<" "<<v<<"/"<<n<<flush;
  if(v!=n){cout<<" FAIL\n";return false;}
 }
 cout<<" FULL\n";
 return true;
}
int main(int argc,char** argv){
 if(argc!=7&&argc!=8) return 2; if(argc==8) perm=stoi(argv[7]);
 const Shape s{stoi(argv[1]),stoi(argv[2]),stoi(argv[3]),stoi(argv[4])};
 const int P=stoi(argv[5]), trials=stoi(argv[6]);
 bool ok=false;
 for(int seed=1;seed<=trials && !ok;seed++){
  switch(P){
  case 7:ok=test<7>(s,seed,false); break;
  case 19:ok=test<19>(s,seed,false); break;
  case 23:ok=test<23>(s,seed,false); break;
  case 103:ok=test<103>(s,seed,false); break;
  case 311:ok=test<311>(s,seed,false); break;
  case 907:ok=test<907>(s,seed,false); break;
  case 383:ok=test<383>(s,seed,false); break;
  case 239:ok=test<239>(s,seed,false); break;
  case 127:ok=test<127>(s,seed,false); break;
  case 149:ok=test<149>(s,seed,false); break;
  case 191:ok=test<191>(s,seed,false); break;
  case 1307:ok=test<1307>(s,seed,false); break;
  case 53:ok=test<53>(s,seed,false); break;
  case 59:ok=test<59>(s,seed,false); break;
  case 1129:ok=test<1129>(s,seed,false); break;
  case 941:ok=test<941>(s,seed,false); break;
  case 283:ok=test<283>(s,seed,false); break;
  case 607:ok=test<607>(s,seed,false); break;
  case 1481:ok=test<1481>(s,seed,false); break;
  default:return 2;
  }
 }
 return ok?0:1;
}
