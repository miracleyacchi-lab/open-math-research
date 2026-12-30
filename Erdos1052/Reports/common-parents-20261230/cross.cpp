// Compare prepare() with a multiplicative enumeration and a downward update
// over the divisors of u+1. Build this translation unit alone.
#define main primary_entry_point
#include "branch.cpp"
#undef main
#include <map>
namespace other {
constexpr int bound=1<<30, cutoff=1<<20, price=5000, prime_bound=24000;
constexpr int64_t unit=100000000000000LL;
vector<bool> ispower;
vector<int> generators;
int code[prime_bound+1],number[prime_bound+1];
map<pair<int,int>,int64_t> totals;
vector<int64_t> weights;
int finite;
int64_t ceil_ratio(int64_t a,int64_t b){return a/b+(a%b!=0);}
void mark(){
    // ispower[k] describes 2k+1. Cross out odd composites first.
    ispower.assign(bound/2,true);ispower[0]=false;
    vector<int> small;
    for(int d=3;d<=bound/d;d+=2){
        if(!ispower[d/2])continue;
        small.push_back(d);
        for(int j=(d*d)/2;j<bound/2;j+=d)ispower[j]=false;
    }
    // Independent construction of the ordered generator and anchor lists.
    generators={2};int b=1;
    for(int p=5;p<=prime_bound;p+=2)if(ispower[p/2]){
        number[p]=generators.size();generators.push_back(p);
        if((p==5||p%6==1)&&b<(1<<22)){code[p]=b;b*=2;}
    }
    assert(b==(1<<22));
    for(int d:small)for(int64_t u=int64_t(d)*d;u<bound;u*=d)ispower[u/2]=true;
}
void backwards(){
    vector<int64_t> best(cutoff+1,ceil_ratio(2*unit,cutoff-1));
    weights.resize(cutoff+1);
    map<int,int64_t> f;
    for(int u=cutoff-1;u>=7;u-=2){
        if(u%3!=1||!ispower[u/2])continue;
        // Rational score, constructed as the sum of three fractions.
        mpq_class x(1,u);
        mpq_class a=(x-x*x/2+x*x*x/3)*unit;
        mpz_class value;
        mpz_cdiv_q(value.get_mpz_t(),a.get_num_mpz_t(),a.get_den_mpz_t());
        int64_t v=value.get_si()+min(best[u],unit/price);
        weights[u]=min(v,unit/price);
        int n=u+1;while(n%2==0)n/=2;
        if(n==1||v>unit/price)f[u]=n==1?v:v-unit/price;
        // Each eligible odd child is a divisor of the odd part of u+1.
        for(int d=1;d<=n/d;d+=2)if(n%d==0){
            best[d]=max(best[d],v);
            best[n/d]=max(best[n/d],v);
        }
    }
    assert(f.size()==rows.size());
    for(auto &r:rows)assert(f.at(r.t)==r.v);
    cout<<"positive weights matched "<<f.size()<<endl;
}
void visit_product(int n,int lo,int mask,int last){
    // Generate each integer using only allowed primes once, including powers.
    if(n>=4&&n%3==1&&(mask||last)&&ispower[n-1]){
        const int64_t t=2LL*n-1;
        int64_t v;
        if(t<=cutoff)v=weights[t];
        else if(2*t-1<bound&&!ispower[t-1])
            v=ceil_ratio(unit,t)+ceil_ratio(unit,4*t-1);
        else v=ceil_ratio(unit,n-1);
        totals[{mask,last}]+=v;
        ++finite;
    }
    const int limit=(bound/2)/n;
    for(int j=lo;j<int(generators.size())&&generators[j]<=limit;j++){
        int p=generators[j];
        visit_product(n*p,j,mask|code[p],(p==2||code[p])?last:number[p]);
    }
}
void compare(){
    mark();backwards();visit_product(1,0,0,0);
    assert(totals.size()==groups.size());
    size_t original=totals.size();
    for(auto g:groups){
        auto it=totals.find({g.mask,g.last});
        assert(it!=totals.end()&&it->second==g.sum);
        totals.erase(it);
    }
    assert(totals.empty()&&finite==8747772);
    cout<<"multiplicative enumeration candidates "<<finite<<", exact group sums matched "<<original<<endl;
}
}
int main(){
    bits=30;k=5000;lim=251;m=22;
    prepare();
    other::compare();
    return 0;
}
