// Price the rows that supply only split primes. Integer verifier, 3 does not divide n.
// Build with g++ -O3 -std=c++17 branch.cpp -lgmpxx -lgmp. Keep assertions enabled.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <limits>
#include <numeric>
#include <unordered_map>
#include <gmpxx.h>
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;
using L=int64_t;
using I=__int128_t;
constexpr L Q=100000000000000LL;
L target;
L logUpper=0; // optional upper bound on Q times log(alpha)

constexpr int U=24000, C=1<<20;
L up(I a,I b){assert(a>=0&&b>0&&(a+b-1)/b<INT64_MAX);return (a+b-1)/b;}
L score(L x){return up(I(Q)*(6*x*x-3*x+2),I(6)*x*x*x);}
int bits,T,k,lim,m,M,capK; // capK = size budget for R, unrelated to K(n)
L cap; // all logarithmic weights are multiplied by Q
vector<int> primes, anchor, idx;
vector<int> bit;
struct Group{int mask,last;L sum;};
vector<Group> groups;
struct Row{L v;int t,p,e;vector<pair<int,int>> uses;};
vector<Row> rows;
void prepare(){
   assert(24<=bits&&bits<=30&&k>=50&&k<=70000&&m>=5&&m<=25);
   T=1<<bits;M=1<<m;
   cap=up(Q,k);assert(cap>=up(2*Q,C-1));
   vector<uint16_t> ps(T/2+1,0);
   vector<bool> isp(T+1,true), pp(T+1,false);
   vector<int> bases(C+1),exps(C+1);
   idx.assign(U+1,-1);bit.assign(U+1,0);
   for(int p=2;p<=T;p++)if(isp[p]){
      if(p<=U&&p>=5){
          idx[p]=primes.size();primes.push_back(p);
          if((p%3==1||p==5)&&int(anchor.size())<m){
             bit[p]=1<<anchor.size();anchor.push_back(p);
          }
      }
      if(p<=T/p)for(int v=p*p;v<=T;v+=p)isp[v]=false;
      int e=0;
      for(L t=p;t<=T;t*=p){
         pp[t]=true;++e;if(t<=C){bases[t]=p;exps[t]=e;}
      }
      if(p>=5&&p<=U)for(int t=p;t<=T/2;t+=p)ps[t]=p;
   }
   assert(int(anchor.size())==m&&lim>=anchor.back()&&lim<=397);
   vector<L> w(C+1,0);
   for(int t=C;t>=7;--t)if(t%6==1&&pp[t]){
      L g=up(2*Q,C-1);
      for(int j=2*t-1;j<=C;j+=6*t)g=max(g,w[j]);
      w[t]=score(t)+min(cap,g);
      L v=w[t]-((t&(t+1))?cap:0);
      if(v>0)rows.push_back({v,t,bases[t],exps[t],{}});
   }
   sort(rows.begin(),rows.end(),[](auto &a,auto &b){
      return a.v!=b.v?a.v>b.v:a.t<b.t;
   });
   unordered_map<L,L> sums;
   int kept=0;
   // For each eligible t=2n-1, store an upper bound on min(cap,W(t)).
   // Keep the set of anchor factors and only the largest remaining prime.
   for(int n=4;n<=T/2;n+=3){
      int t=n*2-1;
      if(!pp[t]||!(t&(t+1)))continue;
      int last=0,mask=0,d=n;
      while(d%2==0)d/=2;
      while(d>1){
         int p=ps[d];if(p==0)break;
         if(bit[p])mask|=bit[p];
         else last=max(last,1+idx[p]);
         do{d/=p;}while(d%p==0);
      }
      if(d>1)continue; // Some factor >U. Its largest non-anchor is priced analytically.
      ++kept;
      L v;
      if(t<=C)v=min(cap,w[t]);
      else if(2*t-1<=T&&!pp[2*t-1])v=up(Q,t)+up(2*Q,8LL*t-2);
      else v=up(2*Q,t-1);
      assert(sums[L(mask)*U+last]<=INT64_MAX-v);
      sums[L(mask)*U+last]+=v;
   }
   for(auto [key,value]:sums)groups.push_back({int(key/U),int(key%U),value});
   sort(groups.begin(),groups.end(),[](auto x,auto y){return x.mask<y.mask;});
   cout<<"groups "<<groups.size()<<" ";
   cout<<"T "<<T<<" C "<<C<<" U "<<U<<" price 1/"<<k<<" rows "<<rows.size()
       <<" finite leaves "<<kept<<" anchors";
   for(int a:anchor)cout<<" "<<a;
   cout<<endl;
}
constexpr int bins=64;
int costbit[U+1];
vector<L> discount;
void init_bins(){
    for(int p=2;p<=U;p++)if(idx[p]!=-1){
       mpz_class z;
       mpz_ui_pow_ui(z.get_mpz_t(),p,bins);
       --z;
       costbit[p]=mpz_sizeinbase(z.get_mpz_t(),2);
    }
    for(int i=0;i<(bits-1)*bins;i++){
       // Upper bound on Q*2^(i/bins)/(T/2).
       mpz_class v=Q;mpz_pow_ui(v.get_mpz_t(),v.get_mpz_t(),bins);
       v<<=i;
       mpz_class rt;
       mpz_root(rt.get_mpz_t(),v.get_mpz_t(),bins);
       ++rt; // also safe when the root is integral
       rt=(rt+(T/2-1))/(T/2);
       assert(rt<=Q&&rt>=1);
       discount.push_back(Q-rt.get_ui());
    }
}
L smooth(int allow,L &large){
    // Upper on the Euler product, lower on the mass discounted below T/2.
    // The increasing loop on j includes all powers of the new prime.
    int left=capK;
    vector<L> a(discount.size(),0);a[0]=Q;
    L mass=Q;
    for(int p:primes){
       if(bit[p]&&!(allow&bit[p]))continue;
       mass=up(I(mass)*p,p-1);
       int b=costbit[p];
       for(int j=b;j<int(a.size());j++)a[j]+=a[j-b]/p;
       if(--left==0)break;
    }
    assert(left==0);
    large=up(I(4)*mass*U,3LL*U*(U-1));
    I saving=0;
    for(int j=0;j<int(a.size());j++)saving+=I(a[j])*discount[j];
    L residual=mass-saving/Q;assert(residual>0);
    return up(I(4)*residual*T,3LL*(T-2));
}
struct Estimate{L tail,leaves;};
unordered_map<L,Estimate> table;
vector<vector<int>> opts;
vector<int> rem,chosen,use,small;
vector<int> seen(C+1);
L nodes,nclosed,best,bestFull;
int deepest;
void setup(){
   small=anchor;
   for(int p:primes)if(p<=lim&&!bit[p])small.push_back(p);
   opts.resize(small.size()+1);
   rem.resize(small.size());
   chosen.resize(small.size());
   use.resize(small.size());
   for(int i=0;i<int(rows.size());i++){
      auto &r=rows[i];
      r.uses.clear();
      for(int j=0;j<int(small.size());j++){
         int x=r.t+1;
         int h=0;while(x%small[j]==0){++h;x/=small[j];}
         if(h)r.uses.emplace_back(j,h);
      }
      r.p=find(small.begin(),small.end(),r.p)-small.begin();
      opts[r.p].push_back(i);
   }
}
int visits=0;
void visit(int i,int mask,L cost){
    if(__builtin_popcount(mask)>capK)return;
    if(++nodes>20000000)throw runtime_error("node cap, no conclusion");
    deepest=max(deepest,i);
    // mask = decided anchor primes charged to R with no selected positive f.
    // All future anchor primes are available until decided.
    int allow=mask|((M-1)^((1<<min(i,m))-1));
    L key=(L(allow)<<5)|__builtin_popcount(mask);
    auto &v=table[key];
    if(!v.tail){
       L large;
       v.tail=smooth(allow,large);v.leaves=0;
       vector<L> prices(primes.size(),0);
       for(auto g:groups)if(!(g.mask&~allow)){
          L &f=g.last?prices[g.last-1]:v.leaves;
          assert(f<=INT64_MAX-g.sum);
          f+=g.sum;
       }
       int remaining=capK-__builtin_popcount(mask);
       assert(remaining>=0&&remaining<int(prices.size()));
       nth_element(prices.begin(),prices.begin()+remaining,prices.end(),greater<L>());
       for(int l=0;l<remaining;l++)v.leaves+=max(large,prices[l]);
    }
    L r=cost+up(4*Q,C)+v.tail+v.leaves;
    assert(visits<INT32_MAX);
    // For growth estimates, charge an upper bound on the mass in
    // [m,m^alpha). Only decided positive f bases are used.
    if(logUpper){
       L charge=up(logUpper,2);
       for(int l=0;l<i;l++)if(chosen[l]>=0)
          charge=up(I(charge)*(small[l]-2),small[l]-1);
       r+=charge;
    }
    const int id=++visits;
    for(int l=0;l<i;l++)use[l]=rem[l];
    // Upper bound on the rest of the f terms. Each term is charged to at most
    // one capacity. Only a complete scan can certify a small enough sum.
    for(auto &t:rows){
        if(t.p<i)continue;
        int y=-1;
        for(auto [j,a]:t.uses){
            if(j>=i)break;
            if(rem[j]<0)continue;
            if(a>rem[j]){y=-2;break;}
            if(y<0)y=j;
        }
        if(y==-2)continue;
        if(y<0){
            int p=(t.p<int(small.size()))?small[t.p]:t.t;
            if(seen[p]==id)continue;
            seen[p]=id;
        }else{if(!use[y])continue;--use[y];}
        r+=t.v;
        if(r>=target&&i<int(small.size()))break;
    }
    if(r<target||i==int(small.size())){
        ++nclosed;best=max(best,r);
        if(i==int(small.size())&&r>bestFull){
            bestFull=r;
            if(r>=target){
                cout<<"open "<<mask<<" upper "<<r<<" tail "<<v.tail<<" leaves "<<v.leaves<<" choices";
                for(int j=0;j<i;j++)cout<<" "<<(chosen[j]<0?chosen[j]:rows[chosen[j]].t);
                cout<<endl;
            }
        }
        return;
    }
    // No positive f at this base. Anchor in R or outside R, respectively.
    chosen[i]=-1;rem[i]=-1;
    visit(i+1,mask|(i<m?1<<i:0),cost);
    if(i<m){chosen[i]=-2;rem[i]=-1;visit(i+1,mask,cost);}
    // Positive f. For an anchor of exponent e>=2 budget e capped leaf
    // charges. An exponent-one prime cannot receive split supply.
    for(int op:opts[i]){
        auto &t=rows[op];bool ok=true;
        for(auto [j,a]:t.uses)if(j<i&&rem[j]>=0&&rem[j]<a){ok=false;break;}
        if(!ok)continue;
        for(auto [j,a]:t.uses)if(j<i&&rem[j]>=0)rem[j]-=a;
        chosen[i]=op;rem[i]=t.e;
        visit(i+1,mask,cost+t.v+(i<m&&t.e>=2?t.e*cap:0));
        for(auto [j,a]:t.uses)if(j<i&&rem[j]>=0)rem[j]+=a;
    }
}
int main(int argc,char**argv){
   assert(argc>=7);
   bits=atoi(argv[1]);k=atoi(argv[2]);lim=atoi(argv[3]);m=atoi(argv[4]);
   prepare();init_bins();setup();
   int begin=5;
   const bool growth=argc%2==0;
   if(growth){
       assert(string(argv[5])=="growth");
       begin=6;
   }
   for(int i=begin;i<argc;i++){
      assert(i+1<argc);capK=atoi(argv[i]);target=atoll(argv[++i]);assert(target>=1 && target<=(growth?Q:69314718055990LL));assert(1<=capK&&capK<=250);
      if(growth){
          logUpper=target;
          target=69314718055990LL;
          cout<<"Qlog "<<logUpper<<" ";
      }
      nodes=nclosed=best=bestFull=deepest=0;
      table.clear();
      visit(0,0,0);
      cout<<"R <= "<<capK<<" threshold "<<target<<" nodes "<<nodes<<" terminal "<<nclosed<<" depth "<<deepest<<" maxUpper "<<best<<" maxFull "<<bestFull<<" ";
      cout<<(best<target?"certified":"above-threshold")<<endl;
   }
   return 0;
}
