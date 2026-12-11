#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using u64=uint64_t;using u128=__uint128_t;
u64 mul(u64 a,u64 b,u64 m){return (u128)a*b%m;}
u64 power(u64 a,u64 b,u64 m){u64 out=1;for(int j=63;j>=0;--j){out=mul(out,out,m);if((b>>j)&1)out=mul(out,a,m);}return out;}
int v2(u64 a){int z=0;while(a%2==0){a/=2;++z;}return z;}
int main(int argc,char**argv){int N=argc>1?atoi(argv[1]):100000000;vector<bool> p(N+1,true);p[0]=p[1]=false;vector<int> small;for(int i=2;i<=N/i;i++)if(p[i]){small.push_back(i);for(int j=i*i;j<=N;j+=i)p[j]=false;}
 auto order=[&](int a,int q){int d=q-1,n=d;vector<int> fac;for(int f:small){if(f>n/f)break;if(n%f==0){fac.push_back(f);while(n%f==0)n/=f;}}if(n>1)fac.push_back(n);for(int f:fac)while(d%f==0&&power(a,d/f,q)==1)d/=f;return d;};
 long long cnt=0,pr=0,dy=0,sz=0,wie=0;for(int q=7;q<=N;q+=6)if(p[q]){cnt++;int t=v2(q-1);if(t<3)continue;if(power(2,(q-1)>>(t-1),q)!=1)continue;pr++;if(power(5,(q-1)/4,q)!=1)continue;dy++;if(power(5,q-1,(u64)q*q)==1){wie++;cerr<<"Wieferich "<<q<<'\n';}int d5=order(5,q);u64 L=lcm(2,d5);if(2*L*L>=(u64)q)continue;sz++;cout<<q<<' '<<order(2,q)<<' '<<d5<<' '<<L<<'\n';}
 cerr<<"N="<<N<<" primes_1mod6="<<cnt<<" pure_and_t3="<<pr<<" dyadic="<<dy<<" size="<<sz<<" Wieferich_after_dyadic="<<wie<<'\n';
}
