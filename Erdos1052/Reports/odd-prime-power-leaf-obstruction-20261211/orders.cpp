#include <iostream>
#include <vector>
#include <cstdint>
#include <numeric>
#include <cstdlib>
#include <algorithm>
using namespace std;
uint64_t pw(uint64_t a,uint64_t n,uint64_t p){uint64_t r=1;while(n){if(n&1)r=(r*a)%p;a=(a*a)%p;n>>=1;}return r;}
int v2(uint64_t n){return __builtin_ctzll(n);}
int main(int argc,char**argv){int N=argc>1?atoi(argv[1]):100000000;vector<int> spf(N+1);vector<int> pr;for(int i=2;i<=N;i++){if(!spf[i]){spf[i]=i;pr.push_back(i);}for(int p:pr){if(p>spf[i]||p>N/i)break;spf[i*p]=p;}}
 long long cnt=0,dy=0,siz=0,pure=0,small=0;for(int q:pr){if(q%6!=1)continue;cnt++;int t=v2(q-1);if(t<3)continue;
 // Test 2-order constraint using odd part of q-1.
 if(pw(2,(q-1)>>(t-1),q)!=1)continue;pure++;
 // v2(order of 5) <= t-2 iff 5^((q-1)/4) ==1.
 if(pw(5,(q-1)/4,q)!=1)continue;dy++;
 int d=q-1,m=q-1;while(m>1){int r=spf[m];while(m%r==0)m/=r;while(d%r==0&&pw(5,d/r,q)==1)d/=r;}
 uint64_t L=lcm(2,d);
 if(2*L*L>=(uint64_t)q)continue;siz++;
 int d2=q-1;m=q-1;while(m>1){int r=spf[m];while(m%r==0)m/=r;while(d2%r==0&&pw(2,d2/r,q)==1)d2/=r;}
 cout<<q<<' '<<d2<<' '<<d<<' '<<L<<'\n';
 }
 cerr<<"N="<<N<<" primes_1mod6="<<cnt<<" pure_and_t3="<<pure<<" dyadic="<<dy<<" size="<<siz<<"\n";
}
