// Exhaustive search by maximal chains. Compile with assertions, 64-bit unsigned long.
#include <bits/stdc++.h>
#include <gmpxx.h>
using namespace std;
using Z=mpz_class;
using U=unsigned long;

constexpr int CAP=16;
constexpr U MaxX=1ul<<61;
constexpr U SV=10000000;
constexpr U MaxW=3800000000UL;
static_assert(sizeof(U)==8);
int part=0; U modn=1, rem=0; U first3=0,last3=ULONG_MAX; U first4=0,last4=ULONG_MAX;
vector<bool> pps; U limit=0;
int sizeB;
U leastRestrict=0, maxRestrict=ULONG_MAX;
vector<unsigned> sieve,powers,primes;
vector<U> selves;

U cnt[CAP],trials[CAP],highest[CAP][CAP],lasttests,solutions;

struct Record{U x,y;};
vector<Record> prefix;
vector<U> used;
Z gcdz(const Z&a,const Z&b){Z t;mpz_gcd(t.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());return t;}
int bits(const Z&a){return mpz_sizeinbase(a.get_mpz_t(),2);}
int v2(U x){assert(x);return __builtin_ctzl(x);}
void fail(string s){
    cerr<<"UNRESOLVED "<<s;
    for(auto r:prefix)cerr<<" "<<r.x<<"-"<<r.y;
    cerr<<endl;
    exit(3);
}
void extend(U hi){
    if(hi<=limit||hi<=SV)return;
    limit=min(MaxW,max(hi,limit*2));
    pps.assign(limit/2+1,true);pps[0]=false;
    for(U p:primes){
        if(p*p>limit)break;
        if(p>2)for(U i=p*p;i<=limit;i+=2*p)pps[i/2]=false;
    }
    for(U p:primes){
        if(p*p>limit)break;
        if(p>2)for(U i=p*p;i<=limit;i*=p)pps[i/2]=true;
    }
}
bool isp(U odd){
    if(odd<=SV){
        if(odd==1)return false;
        U p=sieve[odd];
        do{odd/=p;}while(odd%p==0);
        return odd==1;
    }
    assert(odd<=limit);
    return pps[odd/2];
}
void init(){
    sieve.resize(SV+1);primes.reserve(1000000);powers.reserve(1000000);
    for(U p=2;p<=SV;p++)if(!sieve[p]){
        primes.push_back(p);
        for(U i=p;i<=SV;i+=p)if(!sieve[i])sieve[i]=p;
        if(p>=3)for(U x=p;x<=SV;x*=p)powers.push_back(x);
    }
    sort(powers.begin(),powers.end());
    // A chain sending to its own terminal has y=p^e with e=2^j, j>=1.
    // Enumerate a superset. 2^l divides p^e-1 and p divides 2^l-1.
    for(int j=1;j<=5;++j)for(int l=2;l<=62+j;l++){
        int e=1<<j;
        Z q=Z(1)<<l,M=q-1;
        for(int k=0;k<=e;k++)for(int sign:{-1,1}){
            Z t=k*(Z(1)<<max(0,l-j))+sign;
            if(t<3||t>MaxX+1||mpz_even_p(t.get_mpz_t())||M%t!=0)continue;
            Z y;mpz_pow_ui(y.get_mpz_t(),t.get_mpz_t(),e);
            if((y-1)%q!=0)continue;
            Z x=1+((y-1)>>(l-1));
            if(x<=MaxX&&x>1)selves.push_back(x.get_ui());
        }
    }
    sort(selves.begin(),selves.end());
    selves.erase(unique(selves.begin(),selves.end()),selves.end());
}
// Return base for each actual prime power, 0 for a certified non-power.
// False positives for non-powers are harmless intermediate candidates only.
U base(U x){
    if(x<3||!(x&1))return 0;
    if(x<=SV){
        U p=sieve[x];
        while(x%p==0)x/=p;
        return x==1?p:0;
    }
    for(U p:primes){
        if(p>1000)break;
        if(x%p==0){
            while(x%p==0)x/=p;
            return x==1?p:0;
        }
    }
    Z t=x;
    if(mpz_perfect_power_p(t.get_mpz_t())){
        Z w;
        for(int j=bits(t);j>=2;--j)if(mpz_root(w.get_mpz_t(),t.get_mpz_t(),j))return base(w.get_ui());
        fail("root");
    }
    return mpz_probab_prime_p(t.get_mpz_t(),2)?x:0;
}
vector<U> factors(U x){
    vector<U> v;
    while(x>1&&x<=SV){
        U p=sieve[x];v.push_back(p);
        do{x/=p;}while(x%p==0);
    }
    if(x>1){
        for(U p:primes){
            if(p*p>x)break;
            if(x%p==0){v.push_back(p);do{x/=p;}while(x%p==0);}
        }
        if(x>SV*SV)fail("support factorization "+to_string(x));
        if(x>1)v.push_back(x);
    }
    return v;
}
struct State{
    Z Uo,V;
    int h;
    vector<U> todo,need;
};
bool compatible(U p){
    for(U r:used)if(r==p)return false;
    return true;
}
bool has(const vector<U>&v,U p){return find(v.begin(),v.end(),p)!=v.end();}
bool div(const Z&z,U p){return mpz_divisible_ui_p(z.get_mpz_t(),p);}
void certify(const State& st){
    int a=st.h-1;
    if(a<=0||st.Uo!=1)return;
    if(st.V!=(Z(1)<<a)+1)return;
    Z n=Z(1)<<a,prod=n+1;
    vector<U> bases;
    for(auto r:prefix){
        for(U z=r.x;;z=2*z-1){
            U p=base(z);
            if(!p||p>SV*SV)fail("exact hit requires primality check");
            if(has(bases,p))fail("hit duplicate");
            auto v=factors(z);if(v.size()!=1||v[0]!=p)fail("hit not prime power");
            bases.push_back(p);
            n*=z;prod*=Z(z)+1;
            if(z==r.y)break;
        }
    }
    if(prod!=2*n)fail("hit not solution");
    ++solutions;cout<<"hit "<<n<<" a "<<a<<" b "<<sizeB<<" K ";
    int K=a+1-bases.size();
    for(U p:bases){Z m=n;int e=0;while(div(m,p)){m/=p;e++;}K+=e-1;}
    cout<<K<<" heads";
    for(auto r:prefix)cout<<" "<<r.x<<"-"<<r.y;
    cout<<endl;
}
bool allowedY(int a,const State&st,int s){
    if(a>45)return true;
    U z=(1UL<<a)+1;
    z/=gcdz(z,st.V).get_ui();
    for(U p:used)if(z%p==0)return false;
    int free=s-st.todo.size();
    for(U r:st.todo)while(z%r==0)z/=r;
    if(free==0)return z==1;
    if(free==1)return z==1||base(z);
    for(U p:primes){
        if(p>1000||p*p>z)break;
        if(z%p==0){
            do{z/=p;}while(z%p==0);
            if(--free==0)return z==1;
        }
    }
    return true;
}
U boundX(const State&st,int s,U&lo, int &picked){
    Z A=st.Uo<<st.h;
    Z g=2*st.V-A;if(g<=0)return 0;
    int n=max({1,st.h+s-1,bits(A)-bits(g)});
    Z gap=g<<n;
    while(gap<=A){gap*=2;++n;}
    if(A>g*1000){
        for(int i=0;i<6&&!allowedY(n,st,s);i++){++n;gap*=2;}
        Z highmin=A/g+1;
        if(highmin>MaxX)fail("lower bound");
        lo=max(lo,highmin.get_ui()|1UL);
    }
    picked=n;
    Z top=st.V*(4*s);top<<=n;
    Z den=gap-A;
    // x-1 < top/den
    Z W=(top-1)/den+1;
    if(W>MaxX)fail("bound "+W.get_str()+" s="+to_string(s)+" u="+st.Uo.get_str());
    return W.get_ui();
}
void reverse_p(U p,U lo,U hi,vector<U>&out){
    // 2^(l-1)<=e(p+1)/2. Iterate all exponents with possible x<=hi.
    Z y=p;
    for(int e=1;2*y<=Z(2)+Z(e)*(p+1)*hi;++e,y*=p){
        if(y<lo)continue;
        if((e&(e-1))&&y>hi)continue;
        Z x=y;
        while(x>=lo&&mpz_odd_p(x.get_mpz_t())){
            if(x<=hi)out.push_back(x.get_ui());
            x=(x+1)/2;
        }
    }
}
void smooth(const vector<U>&ps,unsigned j,U v,U lo,U hi,vector<U>&out){
    if(v>lo)out.push_back(v-1);
    U mx=(hi+1)/v;
    for(;j<ps.size()&&ps[j]<=mx;j++)smooth(ps,j,v*ps[j],lo,hi,out);
}
void solve(const State&st,U lo,int s);
void select_x(const State&st,U x,int s){
    ++trials[s];
    if(prefix.size()==1&&x<leastRestrict)return;
    if(x>=maxRestrict&&prefix.size()==1)return;
    if(sizeB==9&&prefix.size()==2){
        bool heavy=(prefix[0].y==5&&prefix[1].x==7&&prefix[1].y==13);
        if((part==1&&heavy)||(part>=2&&!heavy))return;
        if(x<first3||x>=last3)return;
    }
    if(sizeB==9&&prefix.size()==3&&(x<first4||x>=last4||x%modn!=rem))return;
    for(auto r:prefix)if(r.y==(x+1)/2)return;
    U p=base(x);
    if(!p||!compatible(p))return;
    int k=v2(x+1);U d=(x+1)>>k;
    Z D=gcdz(d,st.V);
    Z more=Z(d)/D;
    U m=more.get_ui();
    vector<U> add=factors(m);
    vector<U> tmp=st.todo;
    for(U r:add)if(!has(tmp,r)){
        if(!compatible(r))return;
        tmp.push_back(r);
        if(int(tmp.size())>s)return;
    }
    Z U0=st.Uo*m,V0=st.V/D;
    int h=st.h+k;
    size_t keep=used.size();
    U y=x;
    for(int length=1;;++length,++h){
        if((U0<<h)>=2*V0*y)break;
        used.push_back(p);
        bool req=has(tmp,p);
        if(req||int(tmp.size())<s){
            Z common=req?gcdz(U0,y):1;
            Z rest=U0/common;
            if(!req||!div(rest,p)){
                State next{rest,V0*(y/common),h,{},{}};
                if(s>1){
                    for(U r:tmp)if(r!=p)next.todo.push_back(r);
                    for(U r:st.need)if(div(V0,r))next.need.push_back(r);
                    if(common!=y)next.need.push_back(p);
                }
                prefix.push_back({x,y});
                solve(next,x+2,s-1);
                prefix.pop_back();
            }
        }
        if(req)break;
        if(y>(ULONG_MAX/2))fail("large chain");
        y=2*y-1;
        p=base(y);
        if(!p||!compatible(p))break;
    }
    used.resize(keep);
}
void last(const State&st,U lo,U hi){
    assert(st.h>0);
    Z g=st.V-(st.Uo<<(st.h-1));assert(g>0);
    // 2^k is the exact power of two dividing x+1. t=2^(l-1).
    for(U m=2;m<=hi+1;m*=2){
        Z q=g*m;
        bool exceptional=(q==2*st.Uo);
        Z t=1;
        while(q*t<=st.Uo)t*=2;
        Z upper=(q-2*st.Uo);if(upper<0)upper=-upper;
        upper*=st.V;
        for(;exceptional?t<=4:(q*t-st.Uo<=upper);t*=2){
            ++lasttests;
            Z den=q*t-st.Uo,num=st.V*(2*t-1);
            if(!mpz_divisible_p(num.get_mpz_t(),den.get_mpz_t()))continue;
            Z x=m*(num/den)-1;
            if(x<lo||x>hi)continue;
            select_x(st,x.get_ui(),1);
        }
    }
}
void restricted(const State&st,const vector<U>&pending,U lo,U hi,int s){
    if(lo>hi||int(pending.size())>s)return;
    vector<U> out;
    for(U p:pending)reverse_p(p,lo,hi,out);
    if(int(pending.size())==s-1){
        vector<U> ps=pending;
        ps.insert(ps.end(),st.need.begin(),st.need.end());ps.push_back(2);
        sort(ps.begin(),ps.end());
        smooth(ps,0,2,lo,hi,out);
        for(U x:selves)if(lo<=x&&x<=hi)out.push_back(x);
    }
    sort(out.begin(),out.end());out.erase(unique(out.begin(),out.end()),out.end());
    for(U x:out)select_x(st,x,s);
}
void solve(const State&st,U lo,int s){
    ++cnt[s];
    if(!s){certify(st);return;}
    int free=s-int(st.todo.size());
    if(free<0)return;
    int n=-1; U hi=boundX(st,s,lo,n);
    if(hi<lo)return;
    highest[s][free]=max(highest[s][free],hi);
    if(st.h&&s==1&&free==1){last(st,lo,hi);return;}
    if(free<=1&&hi>100){
        restricted(st,st.todo,lo,hi,s);
    }else{
        if(hi>100000&&n<=45){
            assert(n>0);
            Z A=st.Uo<<st.h;
            Z den=((2*st.V-A)<<(n+1))-A;
            Z num=(st.V*(4*s))<<(n+1);
            Z small=(num-1)/den+1;
            U Y=(1UL<<n)+1;
            vector<U> todo=st.todo;
            for(U p:factors(Y/gcdz(Y,st.V).get_ui())){
                if(!compatible(p)){todo.resize(s+1);break;}
                if(!has(todo,p))todo.push_back(p);
            }
            if(int(todo.size())>=s-1){
                restricted(st,todo,max(lo,(small.get_ui()+1)|1UL),hi,s);
                hi=small.get_ui();
                if(hi<lo)return;
            }
        }
        if(hi>MaxW)fail("wide "+to_string(hi)+" free="+to_string(free));
        extend(hi);
        vector<U> extra;
        if(free==2&&hi>1000){
            for(U p:st.todo)reverse_p(p,lo,hi,extra);
            for(U x:selves)if(lo<=x&&x<=hi)extra.push_back(x);
            sort(extra.begin(),extra.end());
        }
        auto next=[&](U x){
            if(free==2&&hi>1000){
                U d=(x+1)>>v2(x+1);
                if(d!=1&&!isp(d)){
                    for(U r:st.todo)while(d%r==0)d/=r;
                    for(U r:st.need)while(d%r==0)d/=r;
                    if(d!=1&&!isp(d)&&!binary_search(extra.begin(),extra.end(),x))return;
                }
            }
            select_x(st,x,s);
        };
        auto it=lower_bound(powers.begin(),powers.end(),lo);
        for(;it!=powers.end()&&*it<=hi;++it)next(*it);
        for(U x=max(lo,SV+1);x<=hi;x+=2)if(pps[x/2])next(x);
    }
}
int main(int argc,char**argv){
    assert(argc==2||argc==7||argc==11);
    if(argc==11){ first3=stoul(argv[7]);last3=stoul(argv[8]);first4=stoul(argv[9]);last4=stoul(argv[10]); }
    if(argc>=7){
        leastRestrict=stoul(argv[2]);maxRestrict=stoul(argv[3]);
        part=stoi(argv[4]);modn=stoul(argv[5]);rem=stoul(argv[6]);
        assert(part>=0&&part<=2&&modn>0&&rem<modn);
        cout<<"second ["<<leastRestrict<<","<<maxRestrict<<") part "<<part<<" mod "<<modn<<" rem "<<rem<<" third ["<<first3<<","<<last3<<") fourth ["<<first4<<","<<last4<<")"<<endl;
    }
    sizeB=atoi(argv[1]);assert(sizeB>=1&&sizeB<CAP);
    init();
    solve(State{1,1,0,{},{}},3,sizeB);
    cout<<"b "<<sizeB<<" solutions "<<solutions<<" lasttests "<<lasttests<<endl;
    for(int s=sizeB;s>=0;s--){
        cout<<"s "<<s<<" nodes "<<cnt[s]<<" trials "<<trials[s]<<" hi";
        for(int i=0;i<=s;i++)cout<<" "<<highest[s][i];
        cout<<endl;
    }
}
