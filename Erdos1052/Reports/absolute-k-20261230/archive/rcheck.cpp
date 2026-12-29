#include <bits/stdc++.h>
#include <gmpxx.h>
using namespace std;
using U=unsigned long;using Z=mpz_class;
using F=map<U,int>;
static_assert(sizeof(U)==8);
const U M=(1ul<<62)-2;
const int N=3000000;
int sp[N+1];vector<int> pr;vector<array<int,3>> pp;
void init(){
 for(int i=2;i<=N;i++){
 if(!sp[i]){sp[i]=i;pr.push_back(i);}
 for(int p:pr){if(p>sp[i]||1LL*p*i>N)break;sp[p*i]=p;}}
 for(int p:pr)if(p>2){U t=p;int e=1;
 while(t<=N){pp.push_back({int(t),p,e});t*=p;e++;}}
 sort(pp.begin(),pp.end());
}
F fac(U x){
 assert(x);F v;
 if(x>N)for(U p:pr){
  if(x<=N||p>x/p)break;
  while(x%p==0){v[p]++;x/=p;}
 }
 if(x>N){if(x>U(pr.back())*pr.back())throw overflow_error("factor");v[x]++;return v;}
 while(x>1){U p=sp[x];v[p]++;x/=p;}
 return v;
}
U power(U p,int e,U l,int&k){
 U t=1;k=0;while(k<e||t<l){if(t>M/p)return M+1;t*=p;k++;}return t;
}
int a;U nodes,hits,unres,width,mx,tries,sm,dist[64];
vector<U> seq;
void fail(string why,int f,U l=0,U h=0){
 if(++unres<1000){cerr<<why<<" f="<<f<<" ["<<l<<","<<h<<"]";for(U t:seq)cerr<<" "<<t;cerr<<endl;}}
// With no free base, each remaining p^e has dyadic cost 1 or v2(p+1).
bool support(const F&v,int H,int r){
 int hi=H-1;
 for(auto [p,c]:v)if(c>0)hi+=__builtin_ctzl(p+1);
 for(int j=max(1,H+r-1);j<=hi;j++){
  Z Y=(Z(1)<<j)+1;
  for(auto [p,k]:v){
   int e=0;
   while(mpz_divisible_ui_p(Y.get_mpz_t(),p)){Y/=p;e++;}
   if(k<=0&&e>-k){Y=0;break;}
  }
  if(Y==1)return true;
 }
 return false;
}
void dfs(const Z&A,const Z&B,int r,const F&v,int H=0){
 nodes++;
 if(!r){
  if(H>=2 && A*((Z(1)<<(H-1))+1)==(B<<H)){
   Z n=Z(1)<<(H-1);for(U x:seq)n*=x;
   cout<<"solution "<<a<<" "<<n<<" exponent="<<H-1<<" odd";for(U x:seq)cout<<" "<<x;cout<<endl;hits++;
  }
  return;
 }
 if(A>=2*B)return;
 int f=r;for(auto [p,k]:v)if(k>0)f--;assert(f>=0);dist[f]++;
 Z d=2*B-A,L=(2*B-1)/d;
 int low=max(1,H+r-1);
 Z E=Z(1)<<low;
 auto bad=[&](){
  for(auto [p,k]:v)if(!k&&p<=1000&&mpz_fdiv_ui(E.get_mpz_t(),p)==p-1)return true;
  return false;
 };
 while(E*d<=A||bad()){E*=2;low++;}
 Z W=(2*B*r*E)/(E*d-A)-1;
 U prev=seq.empty()?1:seq.back();
 if(L<prev+2)L=prev+2;
 if(W<L)return;
 if(r==1){
  for(int j=low;j<=H+(int)mpz_sizeinbase(W.get_mpz_t(),2)+1;j++,E*=2){
   Z num=A*(E+1),den=E*d-A;
   if(num<L*den)break;
   if(num>W*den||num%den!=0)continue;
   Z t=num/den,w=t+1;
   if((int)mpz_scan1(w.get_mpz_t(),0)+H!=j+1)continue;
   if(t>M){fail("tail size",f);return;}
   try{auto c=fac(t.get_ui());if(c.size()!=1)continue;auto p=c.begin()->first;
    if(v.count(p)&&v.at(p)<=0)continue;
    seq.push_back(t.get_ui());dfs(A*w,B*t,0,v,j+1);seq.pop_back();}
   catch(overflow_error&){fail("tail factor",f);}
  }
  return;
 }
 if(W>M){fail("size",f);return;}
 U lo=L.get_ui(),hi=W.get_ui();mx=max(mx,hi);
 auto take=[&](U t,U p,int e,bool forced){
  tries++;int h=__builtin_ctzl(t+1),left=f+forced-1;
  if(left<0||(!forced&&v.count(p)))return;
  if((v.count(3)&&v.at(3)==0&&t%3==2)||(v.count(5)&&v.at(5)==0&&t%5==4))return;
  if(A*(t+1)>=2*B*t)return;
  F w=v;w[p]-=e;assert(w[p]<=0);
  try{for(auto [q,c]:fac((t+1)>>h)){
   if(!w.count(q)){if(--left<0)return;}
   else if(w[q]<=0&&w[q]+c>0)return;
   w[q]+=c;
  }}catch(overflow_error&){fail("fac",f,t,t);return;}
  if(!left&&!support(w,H+h,r-1))return;
  Z X=A*(t+1),Y=B*t;Z g=gcd(X,Y);
  seq.push_back(t);dfs(X/g,Y/g,r-1,w,H+h);seq.pop_back();
 };
 for(auto [p,k]:v)if(k>0){
  int e;U t=power(p,k,lo,e);
  while(t<=hi){take(t,p,e,true);if(t>hi/p)break;t*=p;e++;}
 }
 if(!f)return;
 auto possible=[&](U x){
  Z num=f,den=x+1;
  for(auto [p,k]:v)if(k>0){
   int e;U t=power(p,k,x+1,e);

   num=num*(t+1)+den;den*=t+1;
  }
  return num*2*B*E>=den*(E*d-A);
 };
 if(!possible(lo))return;
 if(hi-lo>=80&&r>f){U l=lo,h=hi;while(l<h){U m=l+(h-l+1)/2;if(possible(m))l=m;else h=m-1;}hi=l;}
 auto test=[&](U t){

  try{F w=fac(t);if(w.size()==1){auto [p,e]=*w.begin();take(t,p,e,false);}}
  catch(overflow_error&){fail("test",f,t,t);}
 };
 if(f==1&&hi-lo>32){
  int limit=H+(64-__builtin_clzl(hi+1));
  for(auto [p,k]:v)if(k>0)limit+=__builtin_ctzl(p+1);
  bool all=false;
  set<U> ts;
  for(int j=low;j<=limit;j++){
   Z Y=(Z(1)<<j)+1;
   for(auto [p,k]:v){
    int e=0;
    while(mpz_divisible_ui_p(Y.get_mpz_t(),p)){Y/=p;e++;}
    if(k<=0&&e>-k){Y=0;break;}
   }
   if(Y>hi||!Y)continue;
   if(Y==1){all=true;break;}
   try{
    F fs=fac(Y.get_ui());
    if(fs.size()==1){
     U p=fs.begin()->first;
     for(U t=Y.get_ui();t<=hi;){
      if(t>=lo)ts.insert(t);
      if(t>hi/p)break;
      t*=p;
     }
    }
   }catch(overflow_error&){all=true;break;}
  }
  if(!all){for(U t:ts)test(t);return;}
 }
 if(f==1&&hi-lo>30){
  sm++;
  auto smooth=[&](auto&&self,F::const_iterator i,U x)->void{
   if(i==v.end()){if(x>lo)test(x-1);return;}
   auto [p,k]=*i;
   for(int j=0;;j++){
    self(self,next(i),x);
    if((k<=0&&j>=-k)||x>(hi+1)/p)break;
    x*=p;
   }
  };for(U x=2;x<=hi+1;x*=2)smooth(smooth,v.begin(),x);return;
 }
 if(f==2&&hi-lo>10000){
  int limit=H+4+(64-__builtin_clzl(hi+1));
  for(auto [p,k]:v)if(k>0)limit+=__builtin_ctzl(p+1);
  bool ok=true;
  set<U> candidates;
  for(int j=low;j<=limit;j++){
   Z Y=(Z(1)<<j)+1;
   if((Y-1)*d<=A)continue;
   bool excluded=false,got=false;
   for(auto [p,k]:v)if(k==0&&mpz_divisible_ui_p(Y.get_mpz_t(),p)){excluded=true;break;}
   if(excluded)continue;
   // Discover one outside prime among the small divisors or use exhaustive fallback.
   static map<int,vector<U>> cache;
   if(!cache.count(j)){
    auto& primes=cache[j];
    for(U p:pr){
     if(p>2900000)break;
     if(mpz_divisible_ui_p(Y.get_mpz_t(),p))primes.push_back(p);
    }
   }
   for(U p:cache.at(j)){
    if(!v.count(p)){
     if(p<=hi)candidates.insert(p);
     got=true;break;
    }
   }
   if(!got){
    for(auto [p,k]:v)while(mpz_divisible_ui_p(Y.get_mpz_t(),p))Y/=p;
    if(Y>1&&hi<=2900000)continue; if(Y>hi&&Y<Z(2900000)*2900000)continue;
    if(Y>1&&Y<Z(2900000)*2900000){candidates.insert(Y.get_ui());continue;}
    ok=false;break;
   }
  }
  if(ok){
   set<U> values;
   auto add_smooth=[&](auto&&self,F::const_iterator i,U x)->void{
    if(i==v.end()){if(x>lo)values.insert(x-1);return;}
    auto [p,k]=*i;
    for(int j=0;;j++){
     self(self,next(i),x);
     if((k<=0&&j>=-k)||x>(hi+1)/p)break;
     x*=p;
    }
   };
   for(U x=2;x<=hi+1;x*=2)add_smooth(add_smooth,v.begin(),x);
   for(U q:candidates){
    for(U z=q;z<=hi;){
     if(z>=lo)values.insert(z);
     for(U x=z*2;x<=hi+1;x*=2)add_smooth(add_smooth,v.begin(),x);
     if(z>hi/q)break;
     z*=q;
    }
   }
   for(U t:values)test(t);
   return;
  }
 }
 if(hi-lo>80000000){fail("wide",f,lo,hi);return;}
 width=max(width,hi-lo);
 auto it=lower_bound(pp.begin(),pp.end(),array<int,3>{(int)min(lo,U(N+1)),0,0});
 for(;it!=pp.end()&&U((*it)[0])<=hi;++it){auto [t,p,k]=*it;take(t,p,k,false);}
 if(hi>N){
  lo=max(lo,U(N+1));
  if(hi>1000000000||hi-lo>100000000){fail("range",f,lo,hi);return;}
  // Mark composite numbers. Restore powers of primes.
  vector<bool> ok(hi-lo+1,true);
  for(U p:pr){
   if(p*p>hi)break;
   for(U t=max(p*p,(lo+p-1)/p*p);t<=hi;t+=p)ok[t-lo]=false;
  }
  for(U p:pr){
   if(p*p>hi)break;
   if(p==2)continue;
   for(U t=p*p;t<=hi;t*=p)if(t>=lo)ok[t-lo]=true;
  }
  for(U t=lo|1;t<=hi;t+=2)if(ok[t-lo]){
   if(v.count(3)&&v.at(3)==0&&t%3==2)continue;
   test(t);
  }
 }
}
int main(int argc,char**argv){
 init();for(int i=1;i<argc;i++){a=stoi(argv[i]);assert(a>0&&a<44);
 nodes=hits=unres=width=mx=tries=sm=0;fill(dist,dist+64,0);
 clock_t tm=clock();
 dfs(1,1,a,{});
 cout<<"r="<<a<<" nodes="<<nodes<<" solutions="<<hits<<" OPEN="<<unres<<" maxWidth="<<width<<" maxBound="<<mx<<" tried="<<tries<<" smooth="<<sm<<" cpu="<<double(clock()-tm)/CLOCKS_PER_SEC<<" levels";
 for(int j=0;j<=a+1;j++)if(dist[j])cout<<" "<<j<<"="<<dist[j];cout<<endl;
 }}
