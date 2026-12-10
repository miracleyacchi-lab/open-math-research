// Exact outward-rounded upper bounds, residue-restricted forest.
// The packing DP is expressed as gains over disjoint singleton options.
#include <bits/stdc++.h>
using namespace std;using U=uint64_t;using W=__uint128_t;
const int PREC=112;const W S=W(1)<<PREC,LIM=W(1)<<120;
W ceilq(W a,W b){return a/b+(a%b!=0);}
W mulsat(W a,W b){return a>LIM/b?LIM:a*b;}
U power(U x,U d,U p){U v=1;while(d){if(d&1)v=W(v)*x%p;x=W(x)*x%p;d>>=1;}return v;}
vector<bool> isprime;const U MAXS=1<<18;unordered_map<U,bool> memo;
bool possible(W n){if(n<3||n==5||!(n&1)||(n!=3&&n%3!=1))return false;if(n<=MAXS)return isprime[U(n)];if(n>numeric_limits<U>::max())return true;U p=U(n);auto it=memo.find(p);if(it!=memo.end())return it->second;bool ok=true;for(U q:{3,5,7,11,13,17,19,23,29,31,37,41})if(p%q==0){ok=false;break;}if(ok){U d=p-1;int s=0;while(!(d&1)){d>>=1;s++;}for(U a:{2,3,5,7,11,13,17}){U x=power(a,d,p);if(x==1||x==p-1)continue;bool pass=false;for(int i=1;i<s;i++){x=W(x)*x%p;if(x==p-1){pass=true;break;}}if(!pass){ok=false;break;}}}if(memo.size()<1000000)memo[p]=ok;return ok;}
struct State{vector<U> R;W low,up;int k;};
U B;W target,leafZ;int bits;U visits,coarse,refine,dominated;
vector<State> out;
bool near(W up,W Z){return Z>=S||up+2*Z>=target+ceilq(Z,W(1)<<bits);}
vector<W> subsets(vector<U> const& R){vector<W>a(1u<<R.size(),1);for(unsigned m=1;m<a.size();m++){int i=__builtin_ctz(m);a[m]=mulsat(a[m^(1u<<i)],R[i]);}return a;}
W path(W p){W z=0;for(int i=0;i<4;i++){if(p>LIM/8)return z+ceilq(2*S,p-1);W q=2*p-1;if(!possible(q))return z+ceilq(S,p)+ceilq(2*S,(p%3==1?8:4)*p-2);z+=ceilq(S,p);p=q;}return z+ceilq(2*S,p-1);}
W weight(W A){if(A>=LIM)return ceilq(2*S,2*A-2);W p=2*A-1;while(p<=B)p=2*p+1;for(int i=0;i<4;i++){if(possible(p))break;p=2*p+1;}return path(p);}
W pack(vector<W> const& a,int n){unsigned M=a.size();vector<W> base(M),gain(M);vector<vector<unsigned>> options(n);
for(int i=0;i<n;i++)base[1u<<i]=weight(a[1u<<i]);
for(unsigned m=1;m<M;m++)if(m&(m-1)){unsigned b=m&-m;base[m]=base[b]+base[m^b];W p=max<W>(B+1,2*a[m]-1);if(ceilq(2*S,p-1)<=base[m]){dominated++;continue;}W w=weight(a[m]);if(w>base[m]){gain[m]=w-base[m];for(int i=0;i<n;i++)if(m>>i&1)options[i].push_back(m);}else dominated++;}
vector<W>dp(M);for(unsigned m=1;m<M;m++){int i=31-__builtin_clz(m);unsigned b=1u<<i;W v=dp[m^b];for(unsigned j:options[i])if((j&m)==j)v=max(v,gain[j]+dp[m^j]);dp[m]=v;}return base[M-1]+dp[M-1];}
void rec(const State&s,U lo){visits++;if(s.low>=2*S)return;U r=s.R.size();if(lo>=3&&!near(s.up,ceilq(W(2*(r+s.k)+8)*S,lo)))return;if(r>20){cerr<<"frontier too wide; abort\n";exit(2);}auto a=subsets(s.R);if(near(s.up,ceilq(W(2*(r+s.k)+4)*S,B))){coarse++;W z=pack(a,r)+leafZ+ceilq(W(2*s.k)*S,B);refine++;if(near(s.up,z))out.push_back(s);}
for(unsigned m=0;m<a.size();m++){W A=a[m];for(int w=0;2*A-1<=B&&(w==0||s.k);w++,A*=5){W p=2*A-1;while(p<=lo)p=2*p+1;while(p<=B){if(p>=7&&!near(s.up,ceilq(W(2*(r+s.k)+8)*S,p-1)))break;if(possible(p)){State t; t.low=s.low+s.low/p;t.up=s.up+ceilq(s.up,p);t.k=s.k-(w>0);for(unsigned j=0;j<r;j++)if(!(m>>j&1))t.R.push_back(s.R[j]);t.R.push_back(U(p));rec(t,U(p));}p=2*p+1;}}}}
int main(int argc,char**argv){int K=argc>1?atoi(argv[1]):7;bits=argc>2?atoi(argv[2]):11;int end=argc>3?atoi(argv[3]):18; if(bits<=0||bits>=PREC||end>30)return 2;isprime.assign(MAXS+1,true);isprime[0]=isprime[1]=false;for(U p=2;p*p<=MAXS;p++)if(isprime[p])for(U j=p*p;j<=MAXS;j+=p)isprime[j]=false;target=2*S-(W(1)<<(PREC-bits));vector<State>states={{ {},S,S,K }};U lo=1;for(int m=6;m<=end;m+=4){B=U(1)<<m;leafZ=ceilq(16*S,3*(W(1)<<(m+13)));for(int h=m+1;h<=m+11;h+=2)if(isprime[h]&&possible((W(1)<<h)-1))leafZ+=ceilq(2*S,(W(1)<<h)-2);out.clear();visits=coarse=refine=dominated=0;for(auto&s:states)rec(s,lo);cout<<m<<" "<<visits<<" "<<coarse<<" "<<out.size()<<" dominated="<<dominated<<endl;states.swap(out);lo=B;if(states.empty()){cout<<"CLOSED\n";return 0;}}cout<<"UNRESOLVED\n";return 1;}
