#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;using U=uint64_t;
U pw(U a,U b,U m,bool ind){U r=1;if(ind){for(int j=31;j>=0;--j){r=(__uint128_t)r*r%m;if((b>>j)&1)r=(__uint128_t)r*a%m;}}else while(b){if(b&1)r=(__uint128_t)r*a%m;a=(__uint128_t)a*a%m;b>>=1;}return r;}
int main(int argc,char**argv){const int lo=100000001,hi=200000000;bool ind=argc>1;vector<bool> prime(hi+1,true);prime[0]=prime[1]=false;vector<int> small;
if(!ind){for(int p=2;p<=hi/p;++p)if(prime[p]){small.push_back(p);for(int j=p*p;j<=hi;j+=p)prime[j]=false;}}
else{vector<bool> sp(14143,true);sp[0]=sp[1]=false;for(int p=2;p<(int)sp.size();++p)if(sp[p]){small.push_back(p);if(p<14143/p)for(int j=p*p;j<(int)sp.size();j+=p)sp[j]=false;}fill(prime.begin(),prime.end(),false);const int B=1<<19;for(int start=lo;start<=hi;start+=B){int end=min(hi,start+B-1);vector<bool> block(end-start+1,true);for(int p:small){if(p>end/p)break;int j=max(p*p,((start+p-1)/p)*p);for(;j<=end;j+=p)block[j-start]=false;}for(int q=start;q<=end;++q)prime[q]=block[q-start];}}
long long cnt=0,t3=0,dy=0,sz=0,wie=0;for(int q=lo+(1-lo%6+6)%6;q<=hi;q+=6)if(prime[q]){++cnt;int t=__builtin_ctz((unsigned)(q-1));if(t<3||pw(2,(q-1)>>(t-1),q,ind)!=1)continue;++t3;if(pw(5,(q-1)/4,q,ind)!=1)continue;++dy;if(pw(5,q-1,(U)q*q,ind)==1){++wie;cerr<<"Wieferich "<<q<<"\n";}int d=q-1,m=d;vector<int> f;for(int p:small){if(p>m/p)break;if(m%p==0){f.push_back(p);while(m%p==0)m/=p;}}if(m>1)f.push_back(m);if(ind)reverse(f.begin(),f.end());for(int p:f)while(d%p==0&&pw(5,d/p,q,ind)==1)d/=p;U L=lcm(2,d);if(2*L*L>=(U)q)continue;++sz;cout<<q<<' '<<d<<' '<<L<<'\n';}cerr<<cnt<<' '<<t3<<' '<<dy<<' '<<sz<<' '<<wie<<'\n';}
