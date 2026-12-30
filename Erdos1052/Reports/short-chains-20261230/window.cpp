// Upper sets of all heads x <= 2^m eligible for at least k odd prime-power terms.
// Intended for 3 <= k <= 18, m <= 38. No primality assumption about survivors.
#include <cstdint>
#include <vector>
#include <algorithm>
#include <iostream>
#include <cassert>
#include <cstdlib>
#include <numeric>
#ifdef NDEBUG
#error enable assertions
#endif
using namespace std;
using U=uint64_t;
using I=__uint128_t;
constexpr U Q=1000000000000000000ULL;
constexpr unsigned lo=3,hi=18;
const unsigned prices[]={1,200,500,1000,2500,5000,10000,15000,20000,25000,30000,40000,50000,60000,80000,100000};
constexpr unsigned slots=sizeof(prices)/sizeof(*prices);
constexpr U wheel=2*3*5*7*11*13*17*19;
U total[hi+1][slots],cnt[hi+1],firstx[hi+1],lastx[hi+1];
U rounds=0,attempts=0;
vector<unsigned> checks;
// For a genuine prime power any small prime divisor consumes the whole number.
// A surviving strong pseudoprime test is not required. Unresolved composites are allowed.
bool possible(U t){
    for(U p:checks){
        if(p*p>t)return true;
        if(t%p==0){
            while(t%p==0)t/=p;
            return t==1;
        }
    }
    return true;
}
void add(U x,unsigned K){
    ++attempts;
    U t=x;
    for(unsigned j=1;j<=K;++j,t=2*t-1){
        if(!possible(t))return;
        if(j>=3)for(U s=x;s<t;s=2*s-1)if(gcd(s,t)!=1)return;
        if(j<lo)continue;
        if(!cnt[j] || firstx[j]>x)firstx[j]=x;
        lastx[j]=max(lastx[j],x);
        ++cnt[j];
        for(unsigned i=0;i<slots;i++){
            U v=min((2*Q-1)/(x-1)+1,(Q-1)/prices[i]+1);
            assert(total[j][i]<=UINT64_MAX-v);
            total[j][i]+=v;
        }
    }
}
int main(int argc,char** argv){
    assert(argc==4);
    const int m=atoi(argv[1]);
    const unsigned base=atoi(argv[2]),K=atoi(argv[3]);
    assert(m>=20 && m<=38 && base>=lo && base<=K && K<=hi);
    const U X=U(1)<<m;
    U prod=2;
    for(unsigned p=3;p<=401;p+=2){
        bool yes=true;
        for(unsigned i=3;i*i<=p;i+=2)if(p%i==0)yes=false;
        if(yes){checks.push_back(p);if(p<=19)prod*=p;}
    }
    assert(prod==wheel);
    // If any of the first base terms shares a factor with the wheel,
    // it must be p^e for a wheel prime. Include these exceptional heads separately.
    vector<U> extra;
    for(U p:checks){
        if(p>19)break;
        for(U h=1;h<(U(1)<<base);h*=2){
            for(U t=p;t<=1+h*(X-1);){
                if((t-1)%h==0 && (t-1)/h>=2 && ((t-1)/h)%2==0)
                    extra.push_back(1+(t-1)/h);
                if(t>(1+h*(X-1))/p)break;
                t*=p;
            }
        }
    }
    sort(extra.begin(),extra.end());
    extra.erase(unique(extra.begin(),extra.end()),extra.end());
    for(U x:extra)add(x,K);
    for(U r=1;r<wheel;r+=2){
        U t=r;
        bool ok=true;
        for(unsigned j=0;j<base;++j,t=2*t-1)if(gcd(t,wheel)!=1){ok=false;break;}
        if(!ok)continue;
        ++rounds;
        for(U x=r;x<=X;x+=wheel)if(x>=3)add(x,K);
    }
    cout<<"window "<<m<<" "<<base<<" "<<K<<" "<<Q<<" "<<rounds<<" "<<extra.size()<<" "<<attempts<<"\nprices";
    for(auto p:prices)cout<<" "<<p;
    cout<<"\n";
    for(unsigned j=base;j<=K;++j){
        cout<<j<<" "<<cnt[j]<<" "<<firstx[j]<<" "<<lastx[j];
        for(U w:total[j])cout<<" "<<w;
        cout<<endl;
    }
}
