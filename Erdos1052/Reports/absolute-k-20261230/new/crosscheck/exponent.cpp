// Certified free-path search for unitary perfect numbers with r >= 12.
// Compile: g++ -std=c++17 -O3 path.cpp -lgmpxx -lgmp -o path
#include <bits/stdc++.h>
#include <gmpxx.h>
#ifdef NDEBUG
#error Assertions must be enabled
#endif
using namespace std;
using U=unsigned long;
using Z=mpz_class;
static_assert(sizeof(U)==8);
constexpr U Q=10000000000000000UL, N=24000000, INF=1UL<<62;
vector<int> sp(N+1), primes;
U nodes,peak,leaves,scans,depthmax,splitcount,smallgap,shard,parts;
void init(){
 for(int i=2;i<=int(N);++i){
  if(!sp[i]){sp[i]=i;primes.push_back(i);}
  for(int p:primes){if(p>sp[i]||U(i)*p>N)break;sp[p*i]=p;}
 }
}

// Segmented cache for odd integers in frequently scanned intervals.
constexpr U BLOCK=1<<19;
struct Block {
 U lo=INF;
 vector<unsigned char> ok;
 bool query(U n){
  U l=(n/BLOCK)*BLOCK;
  if(lo!=l){
   lo=l;ok.assign(BLOCK/2,1);
   for(U p:primes){
    if(p==2)continue;
    if(p*p>=l+BLOCK)break;
    U r=max(p*p,((l+p-1)/p)*p);
    if(!(r&1))r+=p;
    for(;r<l+BLOCK;r+=p*2)ok[(r-l)>>1]=0;
   }
  }
  return ok[(n-l)>>1];
 }
};
Block cache[127];
bool prime(U x){
 if(x<3||x%2==0)return false;
 if(x<=N)return sp[x]==int(x);
 if(x<12000000000UL)return cache[(x/BLOCK)%127].query(x);
 for(U p:primes){
  if(p*p>x)return true;
  if(x%p==0)return false;
 }
 for(U p=N+1;p<=x/p;p+=2)if(x%p==0)return false;
 return true;
}
bool primeZ(const Z& x){
 if(mpz_fits_ulong_p(x.get_mpz_t()))return prime(x.get_ui());
 for(U p:primes)if(mpz_divisible_ui_p(x.get_mpz_t(),p))return false;
 cerr<<"Candidate too large "<<x<<endl;abort();
}
U odd(U x){assert(x);return x>>__builtin_ctzl(x);}
Z oddz(const Z& x){assert(x>0);return x>>mpz_scan1(x.get_mpz_t(),0);}
Z pw(U p,int e){Z x;mpz_ui_pow_ui(x.get_mpz_t(),p,e);return x;}
U up(U a,U d){assert(d);return 1+(a-1)/d;}
U upz(U a,const Z& d){return d>=a?1:up(a,d.get_ui());}
U repcap(U p,int e){
 assert(e>=2);
 if(e==2&&p<1000000000){
  U x=p*p;
  return up(Q,x)+up(3*Q,2*odd(x-1));
 }
 int E=2;while(E<e)E*=2;
 return upz(Q,pw(p,e))+upz(3*Q,2*oddz(pw(p,E)-1));
}
U cap(U p,int e){
 if(e>1)return repcap(p,e);
 U v=(p+1)/2;
 U one=up(Q,p)+(prime(v)?cap(v,1):0);
 return min(up(3*Q,2*odd(p-1)),max(one,repcap(p,2)));
}
struct Row{U p; int e;};
struct State{
 Z a=1,b=2; // half of the chosen odd product
 vector<Row> fixed;
 map<U,int> left; // assigned exponent less observed incoming valuations
 int h=0;
 bool has(U p) const {for(auto x:fixed)if(x.p==p)return true;return false;}
 bool add(U p,int e,const Z& x){
  if(has(p))return false;
  assert(p>=3&&p<INF&&e>=1&&e<=512&&fixed.size()<512);
  fixed.push_back({p,e});
  left[p]+=e;
  Z y=x+1;
  a*=y;b*=x;
  if(a>=b)return false;
  U t=mpz_scan1(y.get_mpz_t(),0);assert(t<100000);h+=int(t);y>>=t;
  // Partial factorization. Any untested factors are ignored, never assumed.
  for(U v:primes){
   if(y<=N)break;
   if(v*v>y){--left[y.get_ui()];y=1;break;}
   if(v>1500)break;
   while(mpz_divisible_ui_p(y.get_mpz_t(),v)){--left[v];y/=v;}
  }
  if(y<=N){
   U z=y.get_ui();
   while(z>1){U v=sp[z];--left[v];z/=v;}
  }
  for(auto f:fixed)if(left[f.p]<0)return false;
  return true;
 }
};
U nextodd(U p){
 if(p<=N){auto it=lower_bound(primes.begin(),primes.end(),int(p));
  if(it!=primes.end())return *it;}
 assert(p<INF);while(!prime(p))p+=2;
 return p;
}
void dfs(const State& s, int d, U L, vector<Row> pend, int amin, int depth=0){
 if(depth==6&&splitcount++%parts!=shard)return;
 bool quick=depth>=6;
 ++nodes; if(nodes%10000000==0)cerr<<"cut="<<splitcount<<" "<<"progress "<<nodes<<" scans="<<scans<<" peak="<<peak<<endl;assert(depth<1500&&d>=0&&pend.size()+d<=6&&L>=3&&L<INF);
 depthmax=max(depthmax,U(depth));
 if(!d&&pend.empty()){
  ++leaves;
  if(s.fixed.size()>=12&&s.a*((Z(1)<<(s.h-1))+1)==(s.b<<(s.h-1))){
   cerr<<"Unexpected solution"<<endl;abort();
  }
  return;
 }
 U total=0,mx=0;int pos=-1;
 U low=INF;
 for(int i=0;i<int(pend.size());i++){
  auto [q,e]=pend[i];
  if(s.has(q))return;
  if(!d&&pend.size()==1&&s.fixed.size()+1<12&&e>1){
   int E=2;while(E<e)E*=2;
   e=E;pend[i].e=E;
  }
  for(int j=0;j<i;j++)if(pend[j].p==q)return;
  assert(q<INF&&e>=1&&e<=512);
  U r=q;
  if(e==1)while(prime((r+1)/2))r=(r+1)/2;
  if(quick&&e>=2){
    int E=2;while(E<e)E*=2;
    Z lower=2*oddz(pw(q,E)-1)+1;
    r=(lower>=INF?INF:lower.get_ui());
  }
  low=min(low,r);
  U t=cap(q,e);
  if(t>mx){mx=t;pos=i;}
  total+=t;
 }
 auto knownNext=[&](U p){
   return quick&&any_of(pend.begin(),pend.end(),[&](Row f){return f.p==p;});
 };
 // An impossible odd factor of p^(2^j)+1 eliminates all exponents of valuation j.
 if(quick){
  U bnd=min(d?L:INF,low);
  for(int i=0;i<int(pend.size());i++){
    auto [q,e]=pend[i];
    if(q>300||bnd<=17||e>12||pend.size()+d<=1)continue;
    unsigned blocked=0;
    for(U v:primes){
     if(v==2)continue;
     if(v>=bnd||v>271)break;
     if(knownNext(v))continue;
     if(s.has(v)&&s.left.at(v)>0)continue;
     U power=q%v;
     for(int j=0;j<=3;j++){
      if(power==v-1)blocked|=(1<<j);
      power=power*power%v;
     }
    }
    int next=e;
    while(blocked&(1U<<__builtin_ctz(unsigned(next))))++next;
    if(next>e){
      pend[i].e=next;
      dfs(s,d,L,pend,amin,depth+1);return;
    }
  }
 }
 U limit=INF;
 for(auto [q,c]:s.left)if(c<0&&q<low&&!knownNext(q)){limit=q;break;}
 if(limit!=INF&&(!d||L>limit))return;
 // Find the first potentially admissible binary exponent.
 int a=max(amin,s.h+max(12-int(s.fixed.size()),int(pend.size())+d)-1);
 Z Y;
 for(;;a++){
  assert(a<10000);
  Y=(Z(1)<<a)+1;
  if(s.a*Y>=(s.b<<a))continue;
  bool ok=true;
  for(auto [q,c]:s.left)if(c>=0&&c<4&&mpz_divisible_ui_p(Y.get_mpz_t(),q)){
   if(!c){ok=false;break;}
   Z t=Y;
   for(int j=0;j<c && mpz_divisible_ui_p(t.get_mpz_t(),q);j++)t/=q;
   if(mpz_divisible_ui_p(t.get_mpz_t(),q)){ok=false;break;}
  }
  if(ok&&a<60){
   U y=Y.get_ui(),minbase=min(d?L:INF,low);
   for(U p:primes){
    if(p>300||p>=minbase)break;
    if(y%p==0&&!s.has(p)&&!knownNext(p)){ok=false;break;}
   }
   if(ok&&y<=N){
    while(y>1){U p=sp[y];if(p<minbase&&!s.has(p)&&!knownNext(p)){ok=false;break;}y/=p;}
   }
  }
  if(ok)break;
 }
 Z rest=s.b<<a;
 U gap=Z((rest-s.a*Y)*Q/rest).get_ui();
 if(gap<=100){
   ++smallgap;
   if(!d){
    Z M=Z(1)<<512;
    Z diff=(rest-s.a*Y)*M/rest;
    assert(diff>100);
    Z sum=0,top=0;
    for(int i=0;i<int(pend.size());i++){
     auto [q,e]=pend[i];int E=2;while(E<e)E*=2;
     Z c;
     if(e==1)c=3*M/(2*odd(q-1))+1;
     else c=M/pw(q,e)+3*M/(2*oddz(pw(q,E)-1))+2;
     sum+=c;if(c>top){top=c;pos=i;}
    }
    if(sum<diff)return;
   }else{
   cerr<<"gap "<<gap<<" d "<<d<<" a "<<a<<" L "<<L<<" chosen ";
   for(auto [p,e]:s.fixed)cerr<<p<<"^"<<e<<" ";
   cerr<<"pending ";for(auto [p,e]:pend)cerr<<p<<"^>="<<e<<" ";
   cerr<<endl;abort();
   }
 }
 if(total+d*up(5*Q,L-1)<gap)return;
 if(d){
  U L0=L;
  while(up(5*Q,L-1)>mx&&total+d*up(5*Q,L-1)>=gap){
   if(quick&&L>2*L0&&L>200&&(L0<low)){
    dfs(s,d,L,pend,a,depth+1);return;
   }
   U q=nextodd(L);if(q>limit)return;
   L=q+2;++scans;if(scans%20000000==0)cerr<<"cut="<<splitcount<<" "<<"scan "<<scans<<" nodes="<<nodes<<" q="<<q<<" peak="<<peak<<endl;
   peak=max(peak,q);
   if(s.has(q)||any_of(pend.begin(),pend.end(),[=](Row f){return f.p==q;}))continue;
   // The minimum base may have exponent one only at the end of the path.
   int e=prime((q+1)/2)?2:1;
   // If this minimum were simple, every small prime of q+1 must be available.
   U bnd=min(q,low);
   if(quick&&q>=N&&e==1){
     for(U v:primes){
       if(v==2)continue;
       if(v>=bnd||v>199)break;
       if((q+1)%v==0&&!knownNext(v)&&(!s.has(v)||s.left.at(v)==0)){e=2;break;}
     }
   }
   if(e==1&&q<N){
    U y=odd(q+1);
    while(y>1){U v=sp[y];if(v>=bnd)break;
     auto it=s.left.find(v);
     if(!knownNext(v)&&(!s.has(v)||(it!=s.left.end()&&it->second==0))){e=2;break;}
     y/=v;
    }
   }
   U remaining=total+(d-1)*up(5*Q,q-1);
   if(e==2&&remaining+repcap(q,2)<gap&&!prime(2*q-1))continue;
   U inc=remaining+cap(q,e);
   if(inc+up(Q,q-1)<gap)continue;
   bool pred=prime(2*q-1);
   if(!pred&&inc<gap)continue;
   if(inc<gap&&s.a*(2*q)>=s.b*(2*q-1))continue;
   pend.push_back({q,e});
   if(inc>=gap)dfs(s,d-1,L,pend,a,depth+1);
   if(pred){
    State z=s;
    U w=2*q-1;
    for(;;){
     if(!z.add(w,1,Z(w)))break;
     dfs(z,d-1,L,pend,a,depth+1);
     assert(w<INF/2);
     w=2*w-1;
     if(!prime(w))break;
    }
   }
   pend.pop_back();
  }
  if(L>limit||total+d*up(5*Q,L-1)<gap)return;
 }
 assert(pos>=0);
 auto [p,e]=pend[pos];
 pend[pos].e++;
 dfs(s,d,L,pend,a,depth+1);
 pend.erase(pend.begin()+pos);
 Z x=pw(p,e);
 State z=s;
 if(!z.add(p,e,x))return;
 if((e&(e-1))==0&&primeZ((x+1)/2)){
  Z v=(x+1)/2;assert(v<INF);pend.push_back({v.get_ui(),1});
 }
 dfs(z,d,L,pend,a,depth+1);
}
int main(int argc,char** argv){
 parts=argc==4?stoul(argv[3]):1;shard=argc==4?stoul(argv[2]):0;
 assert(parts>0&&shard<parts);
 init();
 for(int d=1;d<=6;d++){
  if(argc>1&&d!=atoi(argv[1]))continue;
  smallgap=splitcount=0;nodes=peak=leaves=scans=depthmax=0;
  State s;dfs(s,d,3,{},11);
  assert(s.add(3,2,Z(9))&&s.add(5,1,Z(5)));dfs(s,d,7,{},11);
  cout<<"D="<<d<<" nodes="<<nodes<<" scans="<<scans<<" peak="<<peak
      <<" shard="<<shard<<"/"<<parts<<" cuts="<<splitcount<<" tiny="<<smallgap<<" complete="<<leaves<<" depth="<<depthmax<<" extra=0"<<endl;
 }
}
