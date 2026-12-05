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
struct Stage {const F& f;int m,nu,mu0,G;array<int,3> g,gm,inv,invprev,K;array<bool,3> sat,verified_sat;
 Stage(const F& f,int m):f(f),m(m),nu(0),G(1){for(int p=1;p<f.n[0];p++)if(p*(f.n[0]+f.n[1]-2-p)>=m){nu=p;break;}mu0=nu?f.d-2*nu:0;for(int i=0;i<3;i++){int n=f.n[i];g[i]=gcd(m,n);gm[i]=gcd(m-1,n);G=lcm(G,g[i]);inv[i]=leastpos(m,g[i],n);invprev[i]=leastpos(m-1,gm[i],n);K[i]=f.N/n-m;auto h=f.n;--h[i];sat[i]=(m-1>=smallrank(h));verified_sat[i]=sat[i]&&known(h);}}
 int residue(int m0,int target,int n,int h,int v)const{if(target%h)return -1;int md=n/h;return mod((target/h)*v-1,md)+1;}
 int upper(int e,array<int,3>& dl,int mode)const {if(e%G||!mu0)return 0;int sum=0;for(int i=0;i<3;i++){int n=f.n[i],s=f.d-n;dl[i]=residue(m,m*s-e,n,g[i],inv[i]);if(dl[i]<1)return 0; int lim=s-ceildiv(e,m-n); if(mode>=3){int u=f.n[(i+1)%3],v=f.n[(i+2)%3]; if(u>v)swap(u,v); int delta=f.N-m*f.d+e; while(dl[i]<=lim){int D=dl[i], ext=(v-u)*min(u,D); int edges=min({u*v-m,u*D,(u*D+ext)/2,D*(D+1)/2}); if(mode>=4){auto S=(mode==4||mode==6||mode==8)?sat:verified_sat;for(int j=0;j<3;j++)if(j!=i&&S[j])edges=min({edges,D,f.n[3-i-j]-1});}if(delta<=(n-2)*edges)break; dl[i]+=n/g[i];}} if(dl[i]>lim)return 0;sum+=dl[i];}return min(mu0,f.d-1-ceildiv(sum,2));}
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
   auto S=(mode==6||mode==8)?sat:verified_sat;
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
   return true;
 }

};
int calc(const F& f,int mode){int a=f.n[0],b=f.n[1],c=f.n[2];if(f.r<=c)return 0;int E=f.d*(f.d+1)/2;for(int n:f.n)E=min(E,(f.r-n)*(f.d-n-1));if(E<=f.Delta)return 0;int L=0;while((L+1)*(L+2)/2<=E)++L;int start=max(c,f.r-L);vector<int> prev(E+1,-1),next(E+1,-1),pred(E+1,-1);prev[0]=0;for(int m=start+1;m<=f.r;m++){Stage st(f,m);fill(next.begin(),next.end(),-1);fill(pred.begin(),pred.end(),-1);next[0]=0;for(int p=0;p<=E;p++)if(prev[p]>=0&&p+prev[p]+1<=E)pred[p+prev[p]+1]=max(pred[p+prev[p]+1],p);int best=-1;for(int e=1;e<=E;e++){best=max(best,pred[e]);if(m==f.r&&e<=f.Delta)continue;if(best<0||e%st.G)continue;array<int,3> dl;int up=min(e,st.upper(e,dl,mode));if(up<=0||e-best>up)continue;if(mode==0){next[e]=e-best;continue;}for(int p=best;p>=max(0,e-up);--p){if(prev[p]<0||p+prev[p]+1>e)continue;int mu=e-p;if(st.good(e,mu,dl,mode)){next[e]=mu;break;}}}prev.swap(next);}for(int e=E;e>f.Delta;--e)if(prev[e]>=0)return e-f.Delta;return 0;}
int main(int argc,char**argv){int A=argc>1?atoi(argv[1]):12,B=argc>2?atoi(argv[2]):18,C=argc>3?atoi(argv[3]):40;int pair=argc>4?atoi(argv[4]):1;int count=0,skip=0,zero[3]={},imp[2]={},newzero[2]={};long long sums[3]={};for(int a=5;a<=A;a++)for(int b=a;b<=B;b++)for(int c=b;c<=min(C,(a-1)*(b-1));c++){F f(a,b,c);if(a*b-f.r==a+b-2){skip++;continue;}int x=calc(f,4),y=x?calc(f,6):0,z=(y&&pair)?calc(f,8):y;assert(0<=z&&z<=y&&y<=x);count++;int v[3]={x,y,z};for(int i=0;i<3;i++){sums[i]+=v[i];zero[i]+=v[i]==0;}imp[0]+=y<x;imp[1]+=z<y;newzero[0]+=x>0&&y==0;newzero[1]+=y>0&&z==0;if(x>0&&z==0)cout<<"NEW_MINIMAL_EXCLUDED "<<a<<" "<<b<<" "<<c<<" "<<x<<" "<<y<<" "<<z<<"\n";}cout<<"range "<<A<<" "<<B<<" "<<C<<" compared "<<count<<" skipped "<<skip<<" pair_enabled "<<pair<<" zeros "<<zero[0]<<" "<<zero[1]<<" "<<zero[2]<<" improvements "<<imp[0]<<" "<<imp[1]<<" newzeros "<<newzero[0]<<" "<<newzero[1]<<" sums "<<sums[0]<<" "<<sums[1]<<" "<<sums[2]<<"\n";}
