// CRT window for 40 successive odd exact powers. Only necessary tests are used.
// An x-1 divisible by a wheel prime is allowed. A term divisible by that prime
// must be a power of it. Such cases are checked separately.
#include <algorithm>
#include <vector>
#include <iostream>
#include <cassert>
#include <cstdint>
#include <string>
#include <numeric>
#ifdef NDEBUG
#error need assertions
#endif
using namespace std;
using U=uint64_t;
using I=__uint128_t;
const vector<U> A={7,41,53,67,71,79},B={2,3,5,11,13,17,19,23,29,37,47,59,61,83};
constexpr I X=I(1)<<65;
constexpr int k=40;
I M=1;
vector<U> ps;
vector<vector<unsigned char>> forbidden(4097);
string display(I n){ return n<10?string(1,char('0'+n)):display(n/10)+char('0'+n%10); }
vector<I> parts(const vector<U>& primes){
    vector<I> a={0};
    for(U p:primes){
        U inv=1;
        I m=M/p;
        while(inv<p && (m*inv)%p!=1)++inv;
        assert(inv<p);
        vector<I> vals;
        for(U v=0;v<p;v++){
            bool ok=true;
            U w=v;
            for(int i=0;i<k;i++,w=w*2%p)if(w==p-1){ok=false;break;}
            if(ok)vals.push_back((m*((v*inv)%p))%M);
        }
        vector<I>b;b.reserve(a.size()*vals.size());
        for(auto t:a)for(auto v:vals)b.push_back(t+v>=M?t+v-M:t+v);
        b.swap(a);
    }
    sort(a.begin(),a.end());
    assert(a.front()==0 && adjacent_find(a.begin(),a.end())==a.end());
    return a;
}
bool admissible(I n){ // n=x-1, 0<n<X
    assert(n>0 && n<X && n%2==0);
    for(U p:ps){
        if(p==2)continue;
        U w=n%p;
        if(!forbidden[p][w])continue;
        for(int i=0;i<k;i++,w=(w*2)%p){
            if(w!=p-1)continue;
            I t=1+(n<<i);
            while(t%p==0)t/=p;
            if(t!=1)return false;
            if(i>0 && ((n<<i)+1)%4!=1)return false;
            if(i+1<k && (n%p)*((U(1)<<(i+1))%p)%p==p-1)return false;
        }
    }
    return true;
}
int main(){
    vector<U> AB=A;AB.insert(AB.end(),B.begin(),B.end());
    for(U i=2;i<=4096;i++){
        bool yes=true;
        for(U j=2;j*j<=i;j++)if(i%j==0)yes=false;
        if(yes)ps.push_back(i);
    }
    for(auto p:ps){
        forbidden[p].resize(p);
        for(U x=0;x<p;x++){
            U v=x;
            for(int i=0;i<k;i++,v=(v*2)%p)if(v==p-1)forbidden[p][x]=1;
        }
    }
    for(auto p:AB){assert(binary_search(ps.begin(),ps.end(),p)&&M%p!=0);M*=p;}
    assert(M<(I(1)<<95) && (I(1)<<81)<M);
    U extra=0;
    for(auto p:AB)if(p>2){
        for(int i=0;i<k;i++){
            for(I t=p;t<=1+(X<<i);t*=p){
                if((t-1)%(I(2)<<i))continue;
                I n=(t-1)>>i;
                if(n==0 || n>=X)continue;
                ++extra;
                if(admissible(n)){cerr<<"exception "<<display(n)<<endl;return 1;}
            }
        }
    }
    auto a=parts(A),b=parts(B);
    cout<<"wheel "<<display(M)<<" parts "<<a.size()<<" "<<b.size()<<" extra "<<extra<<endl;
    // c=-a mod M, in increasing order on [0,M).
    reverse(a.begin()+1,a.end());
    for(size_t i=1;i<a.size();++i)a[i]=M-a[i];
    assert(is_sorted(a.begin(),a.end()));
    // Append only the part of b needed for wraparound.
    auto len=b.size();
    auto wrap=lower_bound(b.begin(),b.end(),I(1)<<81)-b.begin();
    b.reserve(len+wrap);
    for(int i=0;i<wrap;i++){I v=b[i]+M;b.push_back(v);}
    vector<U> start(a.size());
    size_t pos=0;
    for(size_t j=0;j<a.size();j++){
        while(pos<b.size() && b[pos]<a[j])++pos;
        start[j]=pos;
    }
    U near=0;
    for(size_t j=0;j<a.size();j++)for(size_t i=start[j];i<b.size() && b[i]-a[j]<X;i++){
        I n=b[i]-a[j];
        if(!n)continue;
        ++near;
        if(admissible(n)){cerr<<"unresolved "<<display(n)<<endl;return 1;}
    }
    cout<<"near "<<near<<" all excluded"<<endl;
    // Exact number of nonzero residues n < t. Each residue has a unique representation.
    for(unsigned j=65;j<=81;j++)for(unsigned u=0;u<=(j==81?0:1);u++){
        I lim=(I(2+u)<<(j-1));
        U c=0;size_t i=0;
        for(size_t h=0;h<a.size();++h){
            while(i<b.size() && b[i]<a[h]+lim)++i;
            assert(i>=start[h]);
            c+=i-start[h];
        }
        assert(c>0);
        if(lim==X)assert(near==c-1);
        cout<<"below "<<display(lim)<<" "<<c-1<<endl;
    }
    cout<<"complete"<<endl;
}
