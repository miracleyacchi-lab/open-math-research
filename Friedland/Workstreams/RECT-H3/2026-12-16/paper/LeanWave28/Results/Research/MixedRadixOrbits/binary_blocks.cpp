// Exact GF(2) rank of independent prototype specializations for each
// mixed-radix character block. Full rank in each block implies that its
// corresponding characteristic-zero full-rank locus is nonempty.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
struct Coord {int i,j,k;};
uint64_t sample(uint64_t& x){ x^=x<<13;x^=x>>7;x^=x<<17;return x; }
void mask(vector<uint64_t>& m,int row,int col,int stride) {m[row*stride+col/64]|=uint64_t{1}<<(col%64);}
int rank_bits(vector<uint64_t>& m,int rows,int cols,int stride) {
 vector<int> order(rows);
 for(int i=0;i<rows;i++)order[i]=i*stride;
 int t=0;
 for(int j=0;j<cols&&t<rows;j++){
  int w=j/64;auto bit=uint64_t{1}<<(j%64);
  int u=t;while(u<rows&&!(m[order[u]+w]&bit))u++;
  if(u==rows)continue;
  swap(order[t],order[u]);
  const uint64_t* const p=&m[order[t]];
  for(int r=t+1;r<rows;r++){
   uint64_t* const q=&m[order[r]];
   if(q[w]&bit)for(int s=w;s<stride;s++)q[s]^=p[s];
  }
  t++;
 }
 return t;
}
int rtest(int a,int b,int c,int N,const vector<Coord>& group,uint64_t seed) {
 int n=group.size(),S=(n+63)/64,d=a+b+c;
 vector<uint64_t> m((int64_t)S*N*d);
 vector<int> x(a),y(b),z(c);
 int mode=seed%3;
 auto draw=[&](){ auto q=sample(seed);return (mode==0 ? q%2 : mode==1 ? q%4!=0 : q%8>=3); };
 for(int t=0;t<N;t++){
  for(int& i:x)i=draw();for(int& i:y)i=draw();for(int& i:z)i=draw();
  for(int u=0;u<n;u++){
   auto [i,j,k]=group[u];int row=t*d;
   if(y[j]&&z[k])mask(m,row+i,u,S);
   if(x[i]&&z[k])mask(m,row+a+j,u,S);
   if(x[i]&&y[j])mask(m,row+a+b+k,u,S);
  }
 }
 return rank_bits(m,N*d,n,S);
}
int main(int argc,char**argv) {
 if(argc<6 || argc>7) return 2;
 int a=stoi(argv[1]),b=stoi(argv[2]),c=stoi(argv[3]),K=stoi(argv[4]), trials=stoi(argv[5]);
 int den=a+b+c-2,R=(a*b*c+den-1)/den;
 if(R%K) return 2;
 vector<vector<Coord>> groups(K);
 for(int i=0;i<a;i++)for(int j=0;j<b;j++)for(int k=0;k<c;k++)
   groups[(i+a*j+a*b*k)%K].push_back({i,j,k});
 int x=0,hOnly=argc==7?stoi(argv[6]):-1;
 for(int h=0;h<K;h++){
  if(hOnly>=0&&h!=hOnly) continue;
  int n=groups[h].size(),maxr=0;
  uint64_t seed=0;int s;
  for(s=1;s<=trials;s++){
   uint64_t key=0x9e3779b97f4a7c15ULL * ((uint64_t) s+K*h);
   int r=rtest(a,b,c,R/K,groups[h],key);
   maxr=max(maxr,r);
   if(r==n){seed=key;break;}
  }
  if(seed)++x;
  cout<<h<<" "<<maxr<<"/"<<n<<" "<<seed<<" "<<s<<"\n"<<flush;
 }
 if(hOnly>=0) K=1;
 cout<<"Full "<<x<<"/"<<K<<"\n";
 return x==K?0:1;
}
