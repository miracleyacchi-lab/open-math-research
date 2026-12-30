// Exhaustive binary side of the transfer classification.
// Requires 64-bit unsigned long. All bounds are rounded upwards.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <unordered_map>
#include <vector>
#ifdef NDEBUG
#error "assertions required"
#endif
using namespace std;
using U=unsigned long;
using I=__uint128_t;
using Roots=vector<I>;
static_assert(sizeof(U)==8);
#ifdef SECOND
constexpr int MAX_M=98, EXTRA=8, SCALE=21;
#else
constexpr int MAX_M=98, EXTRA=7, SCALE=20;
#endif
constexpr U UNIT=1UL<<SCALE;
static_assert(MAX_M+SCALE+2<128);
mpz_class big(I x){
    if(x>>64) return (mpz_class(U(x>>64))<<64)+U(x);
    return mpz_class(U(x));
}
struct Hash{
    size_t operator()(I q)const{return U(q)^(U(q>>64)*0x9e3779b97f4a7c15UL);}
};
unordered_map<I,bool,Hash> possible;
bool maybe(I q){
    auto it=possible.find(q);
    if(it!=possible.end())return it->second;
    bool ok=true;
    for(U r:{3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97})
        if(q%r==0){ok=(q==r);goto done;}
    {
        mpz_class n=big(q),v,b,t=n-1;
        for(U a:{2,3,5,7,11}){
            b=a;
            mpz_powm(v.get_mpz_t(),b.get_mpz_t(),t.get_mpz_t(),n.get_mpz_t());
            if(v!=1){ok=false;break;}
        }
    }
done:
    if(!ok){
        const auto n=big(q);
#ifdef SECOND
        mpz_class root;
        for(int a:{2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103}){
            if(size_t(a)>=mpz_sizeinbase(n.get_mpz_t(),2))break;
            if(mpz_root(root.get_mpz_t(),n.get_mpz_t(),a)){ok=true;break;}
        }
#else
        ok=mpz_perfect_power_p(n.get_mpz_t());
#endif
    }
    if(possible.size()>600000)possible.clear();
    possible.emplace(q,ok);
    return ok;
}
struct Edge{I q;U mask;int j,k;};
struct Search{
    int p,d; string input;bool away3=false; Roots forbidden,path;
    U begin=0,unitnum=0,pending=0,shard=0,parts=1;
    U nodes=0,alive=0,solutions=0;
    int depth=0;
    struct Divs{vector<int> values;int count=0;};
    unordered_map<int,Divs> divs;
    void visit(int m,int z,int h,const Roots &R){
        if(m!=7){inner(m,z,h,R);return;}
        ++unitnum;
        if((unitnum-1)%parts!=shard)return;
        begin=nodes;auto snapshot=path;
        bool complete=true;
        try{inner(m,z,h,R);}catch(int x){assert(x==1);complete=false;++pending;path=snapshot;}
        assert(path==snapshot);cout<<(complete?"closed":"pending")<<" "<<unitnum<<" "<<nodes-begin<<" "<<z<<" "<<h<<" |";
        for(I q:path)cout<<" "<<big(q);
        cout<<endl;
    }
    void inner(int m,int z,int h,const Roots &R){
        if(m>=7 && nodes-begin>=BUDGET)throw 1;
        if(m>MAX_M||R.size()>62||++nodes>5000000000UL)throw runtime_error("open branch");
        depth=max(depth,m);
#ifdef KMAX
        // U+V contributed by p=3, its descendants and V.
        int slack=KMAX-(p==6561?16:18)-(h-int(path.size()));
        if(slack<0)return;
#else
        int slack=1000000; // unrestricted, at most 62 roots plus the nine charges and one leaf per interval
#endif
        // This specialization is only for the two pure transfers in remaining.in.
        // A terminal root of residue 2 mod 3 must survive when z=1.
        int reserved=-1;
        if(z==1) {
            bool has5=(!path.empty() && path[0]==5);
            for(int i=0;i<int(R.size());++i) {
                I r=R[i];
                if(r%3!=2 || r%4!=1)continue;
                bool ok=false;
                // k=1 forces 5|Y. With component 5 present this root is mandatory.
                // If 5 is not present allow any q intersecting the descent from F_1.
                if(p==6561 && (r==5 || (!has5 && (r%5==0 || r%5==1))))ok=true;
                // k=2 forces 17|Y, forbidden for both inputs.
                if(r%16==1 && (r%257==0 || r%257==1))ok=true;
                if(r%32==1 && (r%65537==0 || r%65537==1))ok=true;
                if(r%64==1 && (r%641<=1 || r%6700417<=1))ok=true;
                if(r%128==1 && (r%274177<=1 || r%67280421310721UL<=1))ok=true;
                if(r%256==1){
                    mpz_class rr=big(r),ss=rr-1,v=2,w=2,g;
                    for(int k=1;k<=MAX_M && !ok && (r-1)%(I(1)<<(k+1))==0;k++){
                        v=v*v%rr;w=w*w%ss;
                        if(k<7)continue;
                        ++v;++w;
                        mpz_gcd(g.get_mpz_t(),v.get_mpz_t(),rr.get_mpz_t());
                        if(g>1)ok=true;
                        mpz_gcd(g.get_mpz_t(),w.get_mpz_t(),ss.get_mpz_t());
                        if(g>1)ok=true;
                        --v;--w;
                    }
                }
                if(!ok)continue;
                if(reserved!=-1){reserved=-2;break;}
                reserved=i;
            }
            if(reserved==-1)return;
        }

        const auto& D=divs.at(z);
        mpz_class L=z;
        for(I r:R)L*=big(r);
        if(p==1)L*=2;
        mpz_class delta=L-(mpz_class(1)<<(d+h+(p==1)));
        if(delta<=0)return;
        if(d+h>=1 && delta==(p==1?2:1) && (m==1||(!path.empty()&&path.back()>(I(1)<<(m-1))))){
            ++solutions;
            cout<<"hit "<<input<<" | "<<d+h;
            for(I q:path)cout<<" "<<big(q);
            cout<<endl;
        }
        constexpr U padding=0;
        if((delta<<m)>L*U(2*R.size()+2*D.count+5+padding))return;
        const I B=I(1)<<m, cut=B<<EXTRA;
        // Cost unit = 1/(2^SCALE B). Binary row plus a unit for omitted split bases.
        U cost=padding+(1UL<<max(0,SCALE+m-max(m,d+h+1)));
        auto price=[&](I q)->U{return U(1+(((B<<(SCALE+1))-1)/(q-1)));};
        U fallback=price(cut);
        vector<U> smallest(R.size(),fallback),largest=smallest,charged(D.count,fallback);
        if(reserved>=0)smallest[reserved]=largest[reserved]=0;
        vector<Edge> edges;
        // Enumerate all subsets with product at most cut/2.
        auto generate=[&](auto&& self,int off,I b,U mask)->void{
            for(int i=off;i<int(R.size()) && R[i]<=cut/(2*b);++i)
                if(i!=reserved)self(self,i+1,b*R[i],mask|(1UL<<i));
            for(int j:D.values){
                if(2*b*j>cut) break;
                int k=1;
                I r=b*2*j;
                while(r-1<=B){++k;r*=2;}
                for(;r<=cut && k<=slack+1;++k,r*=2){
                    I q=r-1;
                    if(!maybe(q))continue;
                    auto conflict=[q](I v){return v<=q ? q%v==0 : v%q==0;};
                    if(any_of(forbidden.begin(),forbidden.end(),conflict) ||
                       any_of(path.begin(),path.end(),conflict))continue;
                    if(q<=2*B)edges.push_back({q,mask,j,k});
                    U costq=price(q);
                    if(2*q<=cut) {
                        for(unsigned c=2;c<=12;c+=2){
                            I next=c*q-1;
                            if(next>=cut || c==12 || (maybe(next) &&
                                none_of(forbidden.begin(),forbidden.end(),[next](I v){return next%v==0;}))) {
                                costq=min(costq,U(1+((B<<SCALE)-1)/q)+price(next));
                                break;
                            }
                        }
                    }
                    if(mask){
                        int lo=__builtin_ctzl(mask),hi=63-__builtin_clzl(mask);
                        smallest[lo]=max(smallest[lo],costq);
                        largest[hi]=max(largest[hi],costq);
                        break; // only the least q matters, at most one q in (B,2B]
                    }else if(j>1){
                        auto w=min_element(charged.begin(),charged.end());
                        *w=max(*w,costq);
                    }else cost+=costq;
                }
            }
        };
        generate(generate,0,1,0);
        // Uncharged leaves with 2^k>cut.
        cost+=4*(UNIT>>EXTRA);
        U a=0,b=0;
        for(U w:smallest)a+=w;
        for(U w:largest)b+=w;
        cost+=min(a,b);
        for(U w:charged)cost+=w;
        if((delta<<(m+SCALE))>L*cost)return;
        ++alive;
        sort(edges.begin(),edges.end(),[](auto &a,auto &b){return a.q<b.q;});
        size_t old=path.size();
        auto add=[&](auto&& self,size_t i,U used,int charge,int height)->void{
            Roots V;
            for(size_t t=0;t<R.size();++t)if(!(used>>t&1))V.push_back(R[t]);
            V.insert(V.end(),path.begin()+old,path.end());
            visit(m+1,charge,height,V);
            for(;i<edges.size();++i){
                auto v=edges[i];
                if(charge%v.j || (v.mask&used) || height-h-int(path.size()-old)+v.k-1>slack)continue;
                path.push_back(v.q);
                self(self,i+1,used|v.mask,charge/v.j,height+v.k);
                path.pop_back();
            }
        };
        add(add,0,0,z,h);
    }
    void run(string line){
        input=line;
        istringstream s(line); s>>p;
        assert(s && (p==6561 || p==19683));
        U w;
        while(s>>w)forbidden.push_back(w);
        assert(s.eof());
        assert((p==6561 && forbidden==Roots({3,7,17,67,83,331,661})) ||
               (p==19683 && forbidden==Roots({3,5,7,13,17,19,103,617,398581})));
        for(int t=1;t<=p;++t)if(p%t==0){
            auto &D=divs[t]; int tmp=t;
            for(int j=1;j<=t;++j)if(t%j==0){
                D.values.push_back(j);
                if(j>1)while(tmp%j==0){tmp/=j;++D.count;}
            }
        }
        d=p==1 ? -1 : 63-__builtin_clzl(U(p));
        away3=any_of(forbidden.begin(),forbidden.end(),[](I q){return q%3==0;});
        visit(1,p,0,{});
        cout<<"partition pending "<<pending<<" of "<<unitnum<<endl;
        cout<<"done "<<input<<" | "<<nodes<<" "<<alive<<" "<<depth<<" "<<solutions<<endl;
    }
};
int main(int argc,char **argv){
    assert(argc==3);
    string line;
    int rows=0;
    while(getline(cin,line)){
        if(line.empty())continue;
        Search task;
        task.shard=stoul(argv[1]);task.parts=stoul(argv[2]);
        assert(task.shard<task.parts);
        cout<<"shard "<<task.shard<<" "<<task.parts<<" "<<BUDGET<<endl;
#ifdef KMAX
        cout<<"KMAX "<<KMAX<<endl;
#endif
        task.run(line);++rows;
    }
    cout<<"complete "<<rows<<endl;
}
