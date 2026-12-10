#include <bits/stdc++.h>
using namespace std; using U=uint64_t; using W=__uint128_t;
const W S=W(1)<<104, LIM=W(1)<<120;
W cd(W a,W b){return a/b+(a%b!=0);}
string str(W n){if(!n)return "0";string s;while(n){s+=char('0'+n%10);n/=10;}reverse(s.begin(),s.end());return s;}
U mp(U a,U e,U n){U v=1;while(e){if(e&1)v=W(v)*a%n;a=W(a)*a%n;e>>=1;}return v;}
unordered_map<U,bool> memo;
bool pos64(U n){if(n<3||n==5||!(n&1)||(n!=3&&n%3!=1))return false;for(U p:{3,5,7,11,13,17,19,23,29,31,37,41})if(n%p==0)return n==p;auto it=memo.find(n);if(it!=memo.end())return it->second;U d=n-1;int t=0;while(!(d&1)){t++;d>>=1;}bool ok=true;for(U a:{2,3,5,7,11,13,17}){U x=mp(a,d,n);if(x==1||x==n-1)continue;bool b=false;for(int j=1;j<t;j++){x=W(x)*x%n;if(x==n-1){b=true;break;}}if(!b){ok=false;break;}}if(memo.size()<2000000)memo[n]=ok;return ok;}
bool poss(W n){return (n==3||n%3==1)&&(n>numeric_limits<U>::max()||pos64(U(n)));}
bool primeint(int h){for(int i=2;i*i<=h;i++)if(h%i==0)return false;return h>=2;}
struct State{vector<U> R;W l,u;int k;};
W target;U B,visited,coarse,extensions;W leafZ;
vector<State> out;
// all powers and products use saturated upper search only beyond 2^120; this yields safe overestimates.
W satmul(W a,W b){return a>LIM/b?LIM:a*b;}
vector<W> subs(const vector<U>& R){vector<W> a(1<<R.size(),1);for(int i=1;i<(int)a.size();i++){int b=__builtin_ctz(i);a[i]=satmul(a[i^(1<<b)],R[b]);}return a;}
W excess(W p){return cd(2*S,p-1);}
// Upper envelope for a path where all high successors are pure. Use at most four unit extensions.
W path_excess(W p){W z=0;for(int i=0;i<4;i++){
 if(p>=LIM/4)return z+excess(p);
 W q=2*p-1;
 if(!poss(q)) return z+cd(S,p)+excess((p%3==1?8:4)*p-1);
 z+=cd(S,p);p=q;
 }return z+excess(p);}
// All path reciprocal sums <= crude V(s)-1; for total product use 1/(1-sum of reciprocal sums).
bool keep(const State& s,const vector<W>& a){int n=s.R.size();W z=cd(W(2*(n+s.k)+4)*S,B);if(s.u+2*z<target)return false;coarse++;
 // For every subset of low frontier used by a first high parent, find a necessary-prime candidate or a conservative fallback.
 vector<W> w(a.size());
 for(int mask=1;mask<(int)a.size();mask++){if(a[mask]>=LIM){w[mask]=excess(2*LIM-1);continue;}W p=2*a[mask]-1;while(p<=B)p=2*p+1;for(int j=0;j<4;j++){if(poss(p))break;p=2*p+1;}w[mask]=path_excess(p);}
 // Each start consumes a disjoint subset. Maximize the sum of upper bounds.
 vector<W> dp(a.size());for(int mask=1;mask<(int)a.size();mask++){int bit=mask&-mask;W best=dp[mask^bit];for(int j=mask;j;j=(j-1)&mask)if(j&bit)best=max(best,w[j]+dp[mask^j]);dp[mask]=best;}
 z=dp.back()+leafZ+cd(W(2*s.k)*S,B);return s.u+2*z>=target;
}
void rec(State const& s,U lo){visited++;if(s.l>=2*S)return; if(lo>=3 && s.u+2*cd(W(2*(s.R.size()+s.k)+8)*S,lo)<target)return;if(s.R.size()>20){cerr<<"too wide, abort\n";exit(2);}auto a=subs(s.R);if(keep(s,a))out.push_back(s);
 for(int mask=0;mask<(int)a.size();mask++){W v=a[mask];for(int w=0;2*v-1<=B && (!w||s.k);w++,v*=5){W p=2*v-1;while(p<=lo)p=2*p+1;while(p<=B){if(p>=7 && s.u+2*cd(W(2*(s.R.size()+s.k)+8)*S,p-1)<target)break;if(pos64(U(p))){State t;t.l=s.l+s.l/p;t.u=s.u+cd(s.u,p);t.k=s.k-(w!=0);t.R.reserve(s.R.size()+1);for(int j=0;j<(int)s.R.size();j++)if(!(mask>>j&1))t.R.push_back(s.R[j]);t.R.push_back(U(p));rec(t,U(p));}p=2*p+1;}}}
}
int main(int ac,char** av){int K=ac>1?atoi(av[1]):2,bits=ac>2?atoi(av[2]):55,end=ac>3?atoi(av[3]):62;target=2*S-(W(1)<<(104-bits));vector<State> s={{ {},S,S,K }};U old=1;for(int m=6;m<=end;m+=4){B=U(1)<<m;leafZ=cd(16*S,3*(W(1)<<(m+13)));for(int h=m+1;h<=m+11;h+=2)if(primeint(h)&&poss((W(1)<<h)-1))leafZ+=cd(2*S,(W(1)<<h)-2);out.clear();visited=coarse=0;for(auto& x:s)rec(x,old);cout<<m<<" "<<visited<<" "<<coarse<<" "<<out.size()<<endl;s.swap(out);old=B;if(s.empty()){cout<<"CLOSED\n";return 0;}}cout<<"UNRESOLVED\n";ofstream f("states"+to_string(bits)+".txt");for(auto& x:s){f<<str(x.l)<<" "<<str(x.u)<<" "<<x.k;for(auto p:x.R)f<<" "<<p;f<<"\n";}}
