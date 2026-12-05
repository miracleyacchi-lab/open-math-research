#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
int ceildiv(int a,int b){assert(a>=0&&b>0);return (a+b-1)/b;}
int mod(int a,int b){int r=a%b;return r<0?r+b:r;}
int leastpos(int m,int target,int n){int g=gcd(m,n); if(target%g)return -1;for(int z=1;z<=n/g;z++)if(mod(m*z-target,n)==0)return z;return -1;}
struct F {array<int,3> n;int N,d,r,Delta; F(int a,int b,int c):n{a,b,c},N(a*b*c),d(a+b+c-2),r(ceildiv(N,d)),Delta(r*d-N){} };
int smallrank(array<int,3> n){sort(n.begin(),n.end());int a=n[0],b=n[1],c=n[2];if(c>(a-1)*(b-1))return min(c,a*b);return ceildiv(a*b*c,a+b+c-2);}
set<array<int,3>> certified;
bool known(array<int,3> n){sort(n.begin(),n.end());int a=n[0],b=n[1],c=n[2];return a<=4||a==c||c>=(a-1)*(b-1)||certified.count(n);}
struct Stage {
 struct Inequality {long long A,B,C,G;}; // G*(A*D+B*E)>=C*delta
 struct Point {int x,y,g;};
 mutable array<vector<vector<Inequality>>,3> hull;
 mutable array<vector<vector<int>>,3> coin;
 const F& f;int m,nu,mu0,G;array<int,3> g,gm,inv,invprev,K;array<bool,3> sat,verified_sat;
 Stage(const F& f,int m):f(f),m(m),nu(0),G(1){for(int p=1;p<f.n[0];p++)if(p*(f.n[0]+f.n[1]-2-p)>=m){nu=p;break;}mu0=nu?f.d-2*nu:0;for(int i=0;i<3;i++){int n=f.n[i];g[i]=gcd(m,n);gm[i]=gcd(m-1,n);G=lcm(G,g[i]);inv[i]=leastpos(m,g[i],n);invprev[i]=leastpos(m-1,gm[i],n);K[i]=f.N/n-m;auto h=f.n;--h[i];sat[i]=(m-1>=smallrank(h));verified_sat[i]=sat[i]&&known(h);}}
 int residue(int m0,int target,int n,int h,int v)const{if(target%h)return -1;int md=n/h;return mod((target/h)*v-1,md)+1;}
 int upper(int e,array<int,3>& dl,int mode)const {if(e%G||!mu0)return 0;int sum=0;for(int i=0;i<3;i++){int n=f.n[i],s=f.d-n;dl[i]=residue(m,m*s-e,n,g[i],inv[i]);if(dl[i]<1)return 0; int lim=s-ceildiv(e,m-n); if(mode>=3){int u=f.n[(i+1)%3],v=f.n[(i+2)%3]; if(u>v)swap(u,v); int delta=f.N-m*f.d+e; while(dl[i]<=lim){int D=dl[i], ext=(v-u)*min(u,D); int edges=min({u*v-m,u*D,(u*D+ext)/2,D*(D+1)/2}); if(mode>=4){auto S=(mode==4||mode==6||mode==8||mode==10||mode==12||mode==13||mode==14)?sat:verified_sat;for(int j=0;j<3;j++)if(j!=i&&S[j])edges=min({edges,D,f.n[3-i-j]-1});}if(delta<=(n-2)*edges)break; dl[i]+=n/g[i];}} if(dl[i]>lim)return 0;sum+=dl[i];}return min(mu0,f.d-1-ceildiv(sum,2));}
 // Build exact lower convex hull of normalized cost pairs for all gains <= L.
 static long long orient(const Point& a,const Point& b,const Point& c){
   long long bx=1LL*b.x*a.g-1LL*a.x*b.g,by=1LL*b.y*a.g-1LL*a.y*b.g;
   long long cx=1LL*c.x*a.g-1LL*a.x*c.g,cy=1LL*c.y*a.g-1LL*a.y*c.g;
   return bx*cy-by*cx;
 }
 void init_budget(int n)const{
   if(!hull[n].empty())return;int dim=f.n[n],h=gm[n],M=dim/h;
   hull[n].resize(dim+1);coin[n].resize(dim+1);
   int cap=(f.d-dim)*(M-1);vector<int> dp(cap+1,100000000);dp[0]=0;
   vector<Point> pts;
   for(int L=1;L<dim;L++){
     for(int x=0;x<M;x++)pts.push_back({x,mod(-L-(m-1)*x,dim),L});
     vector<Point> ps=pts;sort(ps.begin(),ps.end(),[](const Point& a,const Point& b){
       int X=a.x*b.g-b.x*a.g;if(X)return X<0;return a.y*b.g<b.y*a.g;});
     vector<Point> v;
     for(const Point& p:ps){if(!v.empty()&&p.y*v.back().g>=v.back().y*p.g)continue;
       while(v.size()>=2&&orient(v[v.size()-2],v.back(),p)<=0)v.pop_back();v.push_back(p);}
     assert(!v.empty());auto& H=hull[n][L];
     H.push_back({1,0,v.front().x,v.front().g});H.push_back({0,1,v.back().y,v.back().g});
     for(int i=1;i<(int)v.size();i++){
       Point a=v[i-1],b=v[i];long long A=1LL*a.y*b.g-1LL*b.y*a.g,B=1LL*b.x*a.g-1LL*a.x*b.g;
       assert(A>0&&B>0);H.push_back({A,B,A*a.x+B*a.y,a.g});
     }
     if(L%h==0){int g=L/h,k=mod(-g*invprev[n],M);assert(k>0);for(int x=g;x<=cap;x++)dp[x]=min(dp[x],dp[x-g]+k);}
     coin[n][L]=dp;
   }
 }
 bool mixed_budget(int n,int L,int delta,int D,int E)const{
   if(delta<=0)return true;int dim=f.n[n];if(L>=dim)return true;if(L<=0)return false;
   init_budget(n);for(auto H:hull[n][L])if(H.G*(H.A*D+H.B*E)<H.C*delta)return false;
   if(E==0){int h=gm[n];if(delta%h)return false;const auto& dp=coin[n][L];int x=delta/h;if(x>=(int)dp.size()||dp[x]>D)return false;}
   return true;
 }
 // Mixed subset degree feasibility (all degrees are integer relaxations).
 bool degree_possible(int axis,int loD,int hiD,int loE,int hiE,int corank)const{
   int n=f.n[axis],h=gm[axis]; if(loD>hiD||loE>hiE)return false;
   for(int E=loE;E<=hiE;E++){
     int D=residue(m-1,-corank-E,n,h,invprev[axis]);
     if(D<1)continue; int step=n/h;
     if(D<loD)D+=ceildiv(loD-D,step)*step;
     if(D<=hiD)return true;
   }return false;
 }
 bool good(int e,int mu,const array<int,3>& dl,int mode)const {
   int q=f.d-mu,ep=e-mu;if(ep<0)return false;int delta=f.N-m*f.d+e;if(delta<=0)return false;
   int delta0=delta+q; int sum=0;
   auto S=(mode==6||mode==8||mode==10||mode==12||mode==13||mode==14)?sat:verified_sat;
   array<int,3> oldhi{},mx{}; array<vector<int>,3> vals;
   if(mode>=6){
     for(int n=0;n<3;n++){
       int dim=f.n[n],s=f.d-dim,j=m-1-dim;
       int cap=s; if(j>0)cap-=ceildiv(ep,j);else if(ep>0)return false;
       int z=residue(m-1,-delta0,dim,gm[n],invprev[n]);
       if(z<1||z>cap)return false;
       oldhi[n]=z+(cap-z)/(dim/gm[n])*(dim/gm[n]);
       if(oldhi[n]<dl[n])return false;
     }
   }
   for(int i=0;i<3;i++){
     int n=f.n[i],s=f.d-n,h=gm[i],j=m-1-n;
     int lo=max({1,n-mu,ceildiv(delta0,K[i]+1)});int hi=min(n,q-dl[i]);
     int v=(hi>=0)?hi/h*h:-1;
     for(;v>=lo;v-=h){
       if(mode<6){if(mode==1||mode>=3)break;int D=ep+n-v;if(j==0){if(D==0)break;continue;}int dp=residue(m-1,(m-1)*s-D,n,h,invprev[i]);if(dp>=1&&dp<=s-ceildiv(D,j))break;continue;}
       if(mode>=13&&v<n){init_budget(i);int tail=(delta0-v)/h;int cost=mod(-(v/h)*invprev[i],n/h);if((delta0-v)%h||tail<0||tail>=(int)coin[i][v].size()||cost+coin[i][v][tail]>oldhi[i])continue;}
       bool ok=true;
       for(int k=0;k<3;k++){
         int dim=f.n[k];int elo=max(0,dl[k]-(q-v)),ehi=(i==k)?0:v;
         if(i!=k&&S[3-i-k])elo=max(elo,ceildiv(delta0-v,dim-2));
         if(!degree_possible(k,dl[k],oldhi[k],elo,ehi,delta0-v)){ok=false;break;}
       }
       if(ok){vals[i].push_back(v);if(mode<8)break;}
     }
     if(mode>=6){if(vals[i].empty())return false;mx[i]=vals[i][0];sum+=mx[i];}
     else {if(v<lo)return false;sum+=v;}
   }
   if(sum<q+2)return false;
   if(mode<8)return true;
   // Pairwise necessary tests, retaining singleton possibilities but not imposing
   // triple consistency. All actual three-arm rank profiles pass this relaxation.
   for(int i=0;i<3;i++)for(int j=i+1;j<3;j++){
     int k=3-i-j; bool ok=false;
     for(int x:vals[i]){if(ok)break;for(int y:vals[j]){
       if(x+y+mx[k]<q+2)continue;
       int low=max({x,y,q-mx[k]+1}),high=min(q,x+y-1);
       if(S[k]){
         low=max(low,ceildiv(delta0+(f.n[i]-2)*x,f.n[i]-1));
         low=max(low,ceildiv(delta0+(f.n[j]-2)*y,f.n[j]-1));
       }
       for(int g=high;g>=low;g--){
         bool pass=true;
         for(int n=0;n<3;n++){
           int dim=f.n[n],elo=max(0,dl[n]-(q-g)),ehi=g;
           if(n==i)ehi=g-x;else if(n==j)ehi=g-y;else elo=max(elo,dl[n]);
           bool sat_n=false;
           if(n!=i&&S[3-i-n])sat_n=true;
           if(n!=j&&S[3-j-n])sat_n=true;
           if(sat_n)elo=max(elo,ceildiv(delta0-g,dim-2));
           if(!degree_possible(n,dl[n],oldhi[n],elo,ehi,delta0-g)){pass=false;break;}
         }
         if(pass){ok=true;break;}
       }
       if(ok)break;
     }}
     if(!ok)return false;
   }
   if(mode<10)return true;
   // Common ranks for all three pairs, and exterior-degree intersection tolls.
   // Per-node old degrees are still relaxed to independent intervals.
   auto maxE=[&](int n,int lo,int hi,int corank){
     for(int E=hi;E>=lo;--E)if(degree_possible(n,dl[n],oldhi[n],E,E,corank))return E;
     return -1;
   };
   struct P {int rank;array<int,3> E;};
   for(int l0:vals[0])for(int l1:vals[1])for(int l2:vals[2]){
     array<int,3> l{l0,l1,l2};if(l0+l1+l2<q+2)continue;
     array<array<int,3>,3> sm{},sl{};bool pass=true;
     for(int i=0;i<3&&pass;i++)for(int n=0;n<3;n++){
       int lo=max(0,dl[n]-(q-l[i])),hi=(n==i)?0:l[i];
       if(n!=i&&S[3-i-n])lo=max(lo,ceildiv(delta0-l[i],f.n[n]-2));
       sm[i][n]=maxE(n,lo,hi,delta0-l[i]);sl[i][n]=lo;
       if(sm[i][n]<0){pass=false;break;}
     }
     if(!pass)continue;
     array<vector<P>,3> pp; // pair indexed by omitted axis k
     for(int k=0;k<3&&pass;k++){
       int i=(k+1)%3,j=(k+2)%3;
       int lo=max({l[i],l[j],q-l[k]+1}),hi=min(q,l[i]+l[j]-1);
       for(int g=hi;g>=lo;--g){
         int h=l[i]+l[j]-g;P p{g,{}};bool ok=true;
         for(int n=0;n<3;n++){
           int dim=f.n[n];
           int elo=max(0,dl[n]-(q-g)),ehi=g;
           if(n==i)ehi=g-l[i];else if(n==j)ehi=g-l[j];else elo=max(elo,dl[n]+(g<q));
           if((n!=i&&S[3-i-n])||(n!=j&&S[3-j-n]))elo=max(elo,ceildiv(delta0-g,dim-2));
           // Growth on adding a moving arm; strict degree toll on adding a constant own arm if gain positive.
           ehi=min(ehi,sm[i][n]+(n==j?-(g>l[i]):g-l[i]));
           ehi=min(ehi,sm[j][n]+(n==i?-(g>l[j]):g-l[j]));
           // Primitive exterior product of the two singleton spaces.
           ehi=min(ehi,sm[i][n]+sm[j][n]-(h<l[n]));
           // The opposite singleton and this pair have union F.
           elo=max(elo,dl[n]+(g+l[k]-q<l[n])-sm[k][n]);
           p.E[n]=maxE(n,elo,ehi,delta0-g);if(p.E[n]<0){ok=false;break;}
         }
         if(ok)pp[k].push_back(p);
       }
       if(pp[k].empty())pass=false;
     }
     if(!pass)continue;
     auto compatible=[&](int k,int j,const P& p,const P& u){
       int i=3-k-j,h=p.rank+u.rank-q;
       if(h<l[i])return false; // common singleton belongs to intersection
       for(int n=0;n<3;n++){
         int lower=(h<l[n]);
         if(h==l[i])lower=max(lower,sl[i][n]); // equality of subspaces
         if(n!=i&&S[3-n-i])lower=max(lower,ceildiv(delta0-h,f.n[n]-2));
         if(p.E[n]+u.E[n]<dl[n]+lower)return false;
       }
       return true;
     };
     auto exact_axis=[&](int n,const array<P,3>& ps){
       struct DE {int D,E;};array<vector<DE>,3> si,pa;
       auto candidates=[&](int loE,int hiE,int corank){vector<DE> ds;
         for(int D=oldhi[n];D>=dl[n];--D){int modE=mod(-corank-(m-1)*D,f.n[n]);
           for(int E=hiE-mod(hiE-modE,f.n[n]);E>=loE;E-=f.n[n])if(mode<14||mixed_budget(n,l[n],corank,D,E))ds.push_back({D,E});}
         return ds;
       };
       for(int i=0;i<3;i++){si[i]=candidates(sl[i][n],sm[i][n],delta0-l[i]);if(si[i].empty())return false;}
       for(int k=0;k<3;k++){
         int i=(k+1)%3,j=(k+2)%3,g=ps[k].rank;
         int lo=max(0,dl[n]-(q-g));if(n==k)lo=max(lo,dl[n]+(g<q));
         if((n!=i&&S[3-i-n])||(n!=j&&S[3-j-n]))lo=max(lo,ceildiv(delta0-g,f.n[n]-2));
         pa[k]=candidates(lo,ps[k].E[n],delta0-g);if(pa[k].empty())return false;
       }
       for(const DE& x:si[0])for(const DE& y:si[1])for(const DE& z:si[2]){
         array<DE,3> ss{x,y,z};array<vector<DE>,3> psok;bool ok=true;
         for(int k=0;k<3&&ok;k++){
           int i=(k+1)%3,j=(k+2)%3,g=ps[k].rank,h=l[i]+l[j]-g;
           int maxD=min(ss[i].D,ss[j].D),maxE=ps[k].E[n];
           maxE=min(maxE,ss[i].E+(j==n?-(g>l[i]):g-l[i]));
           maxE=min(maxE,ss[j].E+(i==n?-(g>l[j]):g-l[j]));
           maxE=min(maxE,ss[i].E+ss[j].E-(h<l[n]));
           int minE=dl[n]+(g+l[k]-q<l[n])-ss[k].E;
           // Old D toll from the constant-in-old-variable singleton and pair intersection:
           // the sum full contains both; monotonicity already imposed.
           for(const DE& a:pa[k])if(a.D<=maxD&&a.E<=maxE&&a.E>=minE)psok[k].push_back(a);
           if(psok[k].empty())ok=false;
         }
         if(!ok)continue;
         auto edge=[&](int k,int j,const DE& a,const DE& b){int i=3-k-j,h=ps[k].rank+ps[j].rank-q;
           int lo=(h<l[n]);if(h==l[i])lo=max(lo,ss[i].E);
           if(n!=i&&S[3-n-i])lo=max(lo,ceildiv(delta0-h,f.n[n]-2));
           if(a.E+b.E<dl[n]+lo)return false;
           if(h==l[i]&&a.D+b.D<dl[n]+ss[i].D)return false;
           return true;
         };
         for(const DE& a:psok[0])for(const DE& b:psok[1])if(edge(0,1,a,b))for(const DE& c:psok[2])if(edge(0,2,a,c)&&edge(1,2,b,c))return true;
       }
       return false;
     };
     for(const P& p:pp[0])for(const P& u:pp[1])if(compatible(0,1,p,u))for(const P& v:pp[2])if(compatible(0,2,p,v)&&compatible(1,2,u,v)){
       if(mode<12)return true;array<P,3> ps{p,u,v};if(exact_axis(0,ps)&&exact_axis(1,ps)&&exact_axis(2,ps))return true;
     }
   }
   return false;
 }

};
int calc(const F& f,int mode){int a=f.n[0],b=f.n[1],c=f.n[2];if(f.r<=c)return 0;int E=f.d*(f.d+1)/2;for(int n:f.n)E=min(E,(f.r-n)*(f.d-n-1));if(E<=f.Delta)return 0;int L=0;while((L+1)*(L+2)/2<=E)++L;int start=max(c,f.r-L);vector<int> prev(E+1,-1),next(E+1,-1),pred(E+1,-1);prev[0]=0;for(int m=start+1;m<=f.r;m++){Stage st(f,m);fill(next.begin(),next.end(),-1);fill(pred.begin(),pred.end(),-1);next[0]=0;for(int p=0;p<=E;p++)if(prev[p]>=0&&p+prev[p]+1<=E)pred[p+prev[p]+1]=max(pred[p+prev[p]+1],p);int best=-1;for(int e=1;e<=E;e++){best=max(best,pred[e]);if(m==f.r&&e<=f.Delta)continue;if(best<0||e%st.G)continue;array<int,3> dl;int up=min(e,st.upper(e,dl,mode));if(up<=0||e-best>up)continue;if(mode==0){next[e]=e-best;continue;}for(int p=best;p>=max(0,e-up);--p){if(prev[p]<0||p+prev[p]+1>e)continue;int mu=e-p;if(st.good(e,mu,dl,mode)){next[e]=mu;break;}}}prev.swap(next);}for(int e=E;e>f.Delta;--e)if(prev[e]>=0)return e-f.Delta;return 0;}
int main(int argc,char**argv){int A=argc>1?atoi(argv[1]):8,B=argc>2?atoi(argv[2]):12,C=argc>3?atoi(argv[3]):25;int mid=argc>4?atoi(argv[4]):8;int last=argc>5?atoi(argv[5]):14;int count=0,skip=0,z0=0,z1=0,imp=0,newzero=0;long long s0=0,s1=0;for(int a=5;a<=A;a++)for(int b=a;b<=B;b++)for(int c=b;c<=min(C,(a-1)*(b-1));c++){F f(a,b,c);if(a*b-f.r==a+b-2){skip++;continue;}int x=calc(f,mid),y=x?calc(f,last):0;assert(0<=y&&y<=x);count++;s0+=x;s1+=y;z0+=x==0;z1+=y==0;imp+=y<x;newzero+=x>0&&y==0;if(x>0&&y==0)cout<<"NEW_MINIMAL_EXCLUDED "<<a<<" "<<b<<" "<<c<<" "<<x<<" "<<y<<endl;}cout<<"range "<<A<<" "<<B<<" "<<C<<" modes "<<mid<<" "<<last<<" compared "<<count<<" skipped "<<skip<<" zeros "<<z0<<" "<<z1<<" improvements "<<imp<<" newzeros "<<newzero<<" sums "<<s0<<" "<<s1<<endl;}
