// Exact ten-character tangent-span test for 10 x 25 x 29, r=117 over F_11.
// Output lists ranks of all independent torus-character blocks in the actual
// orbit map, not a genericity assumption. No floating point arithmetic.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
constexpr int a=10,b=25,c=29,K=10,P=11,R=11,N=a*b*c/K;
uint64_t st=1;
int rnd(){st ^= st << 13; st ^= st >> 7; st ^= st << 17; return st%P;}
struct pt{array<int,a> x; array<int,b> y; array<int,c> z;};
int mod(int v){return v%P;}
int idx(int i,int j,int k){return (i*b+j)*c+k;}
int weight(int i,int j,int k){return (i+j+k)%K;}
struct C{int i,j,k;};
int rk(vector<vector<int>>& m) {
  int n=m.size(), v=m[0].size(), t=0;
  int inv[P]={0};for(int p=1;p<P;p++)for(int q=1;q<P;q++)if(p*q%P==1)inv[p]=q;
  for(int i=0;i<v&&t<n;i++){
    int u=t; while(u<n&&!m[u][i])u++;
    if(u==n) continue;
    swap(m[u],m[t]);
    auto& s=m[t];
    int p=inv[s[i]];
    for(int j=i;j<v;j++)s[j]=mod(s[j]*p);
    for(int l=t+1;l<n;l++) if(m[l][i]){
      auto& d=m[l];int f=P-d[i];d[i]=0;
      for(int j=i+1;j<v;j++) d[j]=mod(d[j]+f*s[j]);
    }
    ++t;
  }
  return t;
}
int verify(uint64_t seed){
 st=seed;
 vector<pt> ps(R+3);
 for(int t=0;t<R+1;t++){
   auto& w=ps[t];
   for(int i=0;i<a;i++)w.x[i]=t<R||i%2==0?rnd():0;
   for(int j=0;j<b;j++)w.y[j]=t<R||j%2==0?rnd():0;
   for(int k=0;k<c;k++)w.z[k]=t<R||k%2==t-R?rnd():0;
 }
 array<int,3> fixed[2];
 auto possible=[&](){
  for(int h=0;h<K;h++){
   // The size-five orbit contributes 31 expected directions in each character.
   int cap=R*(a+b+c-2)+31;
   for(auto [x,y,z]:fixed){
    cap+=(h+2*K-y-z)%K<a;
    cap+=2+((h+2*K-x-z)%K<b%K);
    cap+=2+((h+2*K-x-y)%K<c%K);
    cap-=2*((x+y+z)%K==h);
   }
   if(cap<N)return false;
  }
  return true;
 };
 int ntry=0;
 do {
  for(auto& u:fixed){ u[0]=rnd()%a; u[1]=rnd()%b;u[2]=rnd()%K; }
 } while(!possible()&&++ntry<1000000);
 if(!possible()) {cout<<"no valid capacity selection\n";return 0;}
 for(int q=0;q<2;q++){
   auto [x,y,z]=fixed[q];auto& w=ps[R+1+q];w.x[x]=1;w.y[y]=1;w.y[y+K]=1+rnd()%(P-1); if(y+2*K<b)w.y[y+2*K]=1+rnd()%(P-1);w.z[z]=1;w.z[z+K]=1+rnd()%(P-1);
   if(z+2*K<c)w.z[z+2*K]=1+rnd()%(P-1);
 }
 cout<<"fixed "<<fixed[0][0]<<","<<fixed[0][1]<<","<<fixed[0][2]<<" "
    <<fixed[1][0]<<","<<fixed[1][1]<<","<<fixed[1][2]<<" ";
 int all=0; cout<<"seed "<<seed<<":"<<flush;
 for(int h=0;h<K;h++){
   vector<C> cs;
   for(int i=0;i<a;i++)for(int j=0;j<b;j++)for(int k=0;k<c;k++)
     if(weight(i,j,k)==h)cs.push_back({i,j,k});
   vector<vector<int>> m;
   for(auto& w:ps){
     vector<vector<int>> block(a+b+c, vector<int>(cs.size()));
     for(int u=0;u<(int)cs.size();u++){
       auto [i,j,k]=cs[u];
       block[i][u]=mod(w.y[j]*w.z[k]);
       block[a+j][u]=mod(w.x[i]*w.z[k]);
       block[a+b+k][u]=mod(w.x[i]*w.y[j]);
     }
     for(auto& row:block) if(any_of(row.begin(),row.end(),[](int x){return x!=0;}))
        m.push_back(move(row));
   }
   int q=rk(m); all+=q; cout<<" "<<q<<"/"<<cs.size()<<flush;
 }
 cout<<" total "<<all<<"/"<<a*b*c<<'\n';return all==a*b*c;
}
int main(int argc,char**argv){uint64_t lo=argc>1?stoull(argv[1]):1, hi=argc>2?stoull(argv[2]):lo;
 for(uint64_t s=lo;s<=hi;s++)if(verify(s))return 0;return 1;}
