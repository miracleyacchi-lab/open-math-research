// Cross-check 40-term window by writing z=M*(a+U*j).
// No project header, no large-modulus CRT list, no primality routine from the primary run.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <utility>
#include <vector>
#ifdef NDEBUG
#error enable assertions
#endif
using u64 = uint64_t;
using big = __uint128_t;
using namespace std;
constexpr u64 M=87460230, U=3511863077, V=8935420361, inv=3018645844;
const big limit=big(1)<<65;
const vector<int> fixedP{2,3,5,11,13,19,29,37};
const vector<int> leftP{17,23,41,47,59,79},rightP{7,53,61,67,71,83};
vector<int> primes;
vector<vector<int>> hit(4097);
big decimal(string s){
    big n=0;
    for(char c:s){assert(c>='0'&&c<='9');n=n*10+c-'0';}
    return n;
}
void init(){
    vector<bool> ok(4097,true);
    for(int p=2;p<=4096;p++)if(ok[p]){
        for(int j=2*p;j<=4096;j+=p)ok[j]=false;
        primes.push_back(p);
        // Record the first index at which each residue is impossible unless a pure power.
        hit[p].assign(p,-1);
        for(int i=39;i>=0;i--){
            int m=(u64(1)<<i)%p;
            for(int r=0;r<p;r++)if((r*m+1)%p==0)hit[p][r]=i;
        }
    }
    u64 prod=1;
    for(int p:fixedP){
        assert(ok[p]&&hit[p][0]==-1&&count(hit[p].begin(),hit[p].end(),-1)==1);
        prod*=p;
    }
    assert(prod==M&&big(inv)*U%V==1);
}
vector<u64> lift(const vector<int>& ps,u64 scale,u64 mod){
    u64 m=1;
    vector<u64> values{0};
    for(int p:ps){
        assert(!hit[p].empty() && m%p && scale%p);
        vector<u64> next;
        for(int k=0;k<p;k++){
            u64 step=k*m;
            for(u64 x:values){
                u64 n=step+x;
                if(hit[p][(scale%p)*(n%p)%p]<0)next.push_back(n);
            }
        }
        m*=p;
        values.swap(next);
    }
    assert(m==mod && is_sorted(values.begin(),values.end()));
    return values;
}
// If a term is divisible by p but not a power of p the entire chain is impossible.
// Only the first such term per prime is needed.
u64 tested=0;
void exclude(big z){
    assert(z>0&&z<limit&&z%2==0);
    ++tested;
    for(int p:primes){
        int i=hit[p][z%p];
        if(i<0)continue;
        big w=(z<<i)+1;
        assert(w%p==0);
        while(w%p==0)w/=p;
        if(w!=1)return;
    }
    cerr<<"survivor"<<endl;
    abort();
}
int main(){
    init();
    for(auto ps:{fixedP,leftP,rightP})for(int p:ps)if(p>2){
        for(big power=p;power<(limit<<39)+1;power*=p){
            big z=power-1;
            for(int i=0;i<40 && z%2==0;i++,z/=2)if(z<limit)exclude(z);
        }
    }
    cout<<"exceptions "<<tested<<endl;
    assert(tested==837);
    auto A=lift(leftP,M,U);
    auto b=lift(rightP,M*U,V);
    vector<pair<u64,u64>> shifted;
    for(u64 a:A)shifted.emplace_back(big(inv)*a%V,a);
    sort(shifted.begin(),shifted.end());
    cout<<"lists "<<A.size()<<" "<<b.size()<<endl;
    // Double the short prefix needed by a wrap modulo V.
    u64 n0=b.size();
    for(u64 i=0;i<n0 && b[i]<8000000;i++){u64 x=b[i]+V;b.push_back(x);}
    vector<unsigned> low;
    u64 start=0;
    for(auto a:shifted){
        while(start<b.size()&&b[start]<a.first)++start;
        assert(start<100000000);
        low.push_back(start);
    }
    ifstream in("forty.log");
    string line;
    getline(in,line);getline(in,line);
    tested=0;
    for(unsigned k=0;k<=32;k++){
        big t=big(2+k%2)<<(64+k/2);
        u64 tmax=(t-1)/M, J=tmax/U, r=tmax%U;
        assert(tmax*big(M)<t&&big(tmax+1)*M>=t && J<8000000);
        u64 countAll=0,end=0;
        for(u64 i=0;i<shifted.size();i++){
            auto [s,a]=shifted[i];
            while(end<b.size() && b[end]<s+J)++end;
            u64 hi=end+(end<b.size() && b[end]==s+J && a<=r);
            assert(hi>=low[i]);
            countAll+=hi-low[i];
            if(k==0)for(u64 l=low[i];l<hi;l++){
                big z=big(M)*(a+U*(b[l]-s));
                if(z)exclude(z);
            }
        }
        string tag,lim;u64 expected;
        in>>tag>>lim>>expected;
        assert(in && tag=="below" && decimal(lim)==t && countAll==expected+1);
        if(k==0)assert(tested==expected);
    }
    string tag;
    in>>tag;
    assert(tag=="complete");
    cout<<"nonzero below 2^65 "<<tested<<" all excluded"<<endl;
    cout<<"all 33 thresholds agree"<<endl;
}
