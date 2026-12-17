#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
using namespace std; using Z=__int128_t; using U=__uint128_t; using ll=long long;
Z K(ll x,int i){ Z a=0,b=1;for(int r=1;r<i;r++){Z z=(x-2)*b-a+1;a=b;b=z;}return 2*b-1;}
// Monotone comparison without evaluating a possibly enormous N_i(x).
bool leN(ll x,int i,Z n){Z a=0,b=1;for(int r=1;r<i;r++){Z c=(x-2)*b-a+1;a=b;b=c;Z k=2*b-1;if(k>n/x/(k+1))return false;}return true;}
U sqr(U x){return x*x;}
U isqrt(U x){U r=(U)sqrtl((long double)x);while(r && r>x/r)--r;while(r+1<=x/(r+1))++r;return r;}
Z gcd128(Z a,Z b){while(b){Z c=a%b;a=b;b=c;}return a;}
string out(Z x){if(x==0)return "0";string s;while(x){s+=char('0'+x%10);x/=10;}reverse(s.begin(),s.end());return s;}
int main(int argc,char**argv){ll M=argc>1?stoll(argv[1]):7;assert(M>=1 && M<=13);ll M2=M*M;ll M7=1;for(int i=0;i<7;i++)M7*=M;ll cap=max(63LL,(M7-1)/3);ll start=argc>2?stoll(argv[2]):5,end=argc>3?stoll(argv[3]):cap;assert(start>=5&&start<=end&&end<=cap);ll rows3=0,rows4=0,nonempty=0,candidates=0,divisible=0,balanced=0,transfer=0,hits=0;
 auto check=[&](ll p,int i,Z k,Z n){bool possible=false;for(ll z=3;z<=M;z+=2)if(k%z==0||(k+1)%z==0){possible=true;break;}if(!possible)return;ll lo=max(4LL,(ll)(k/(Z(p)*M2))+1),hi=p-1;if(lo>hi||!leN(lo,i+1,n))return;nonempty++;ll L=lo,R=hi;while(L<R){ll mid=L+(R-L+1)/2;if(leN(mid,i+1,n))L=mid;else R=mid-1;}for(ll q=lo;q<=L;q++){candidates++;if(n%q)continue;divisible++;U w=1+4*U(n/q);U z=isqrt(w);if(sqr(z)!=w)continue;Z l=(z-1)/2;if(l<=k||l%2==0||l*(l+1)!=n/q)continue;balanced++;Z D=gcd128(k,l),u=k/D,v=l/D;Z a=u/gcd128(u,q),b=v/gcd128(v,p);if(min(a,b)>M)continue;transfer++;Z t0=0,t1=1;int j=1;while(2*t1-1<l){Z t2=(q-2)*t1-t0+1;t0=t1;t1=t2;j++;}if(2*t1-1==l){hits++;cout<<"COLLISION "<<p<<" "<<i<<" "<<q<<" "<<j<<" N="<<out(n)<<endl;}}};
 for(ll p=start;p<=end;p++){Z k=K(p,3);rows3++;check(p,3,k,Z(p)*k*(k+1));}
 if(start==5)for(ll p=5;p<2*M2;p++){Z a=K(p,3),b=K(p,4);int i=4;while(b<Z(p)*p*M2){rows4++;check(p,i,b,Z(p)*b*(b+1));
 Z c=(p-2)*b-a+(p-2);a=b;b=c;i++;}}
 cout<<"M="<<M<<" pcap3="<<cap<<" start="<<start<<" end="<<end<<" rows_i3="<<rows3<<" rows_i_ge4="<<rows4<<" nonempty="<<nonempty<<" q_candidates="<<candidates<<" divisible="<<divisible<<" balanced="<<balanced<<" transfer="<<transfer<<" hits="<<hits<<endl;return hits?1:0;}
