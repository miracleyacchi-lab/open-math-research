#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
int ceildiv(int a,int b){assert(a>=0&&b>0);return (a+b-1)/b;}
int mod(int a,int b){int r=a%b;return r<0?r+b:r;}
int leastpos(int m,int target,int n){int g=gcd(m,n); if(target%g)return -1;for(int z=1;z<=n/g;z++)if(mod(m*z-target,n)==0)return z;return -1;}
struct F {array<int,3> n;int N,d,r,Delta; F(int a,int b,int c):n{a,b,c},N(a*b*c),d(a+b+c-2),r(ceildiv(N,d)),Delta(r*d-N){} };
struct Stage {const F& f;int m,nu,mu0,G;array<int,3> g,gm,inv,invprev,K;
 Stage(const F& f,int m):f(f),m(m),nu(0),G(1){for(int p=1;p<f.n[0];p++)if(p*(f.n[0]+f.n[1]-2-p)>=m){nu=p;break;}mu0=nu?f.d-2*nu:0;for(int i=0;i<3;i++){int n=f.n[i];g[i]=gcd(m,n);gm[i]=gcd(m-1,n);G=lcm(G,g[i]);inv[i]=leastpos(m,g[i],n);invprev[i]=leastpos(m-1,gm[i],n);K[i]=f.N/n-m;}}
 int residue(int m0,int target,int n,int h,int v)const{if(target%h)return -1;int md=n/h;return mod((target/h)*v-1,md)+1;}
 int upper(int e,array<int,3>& dl,int mode)const {if(e%G||!mu0)return 0;int sum=0;for(int i=0;i<3;i++){int n=f.n[i],s=f.d-n;dl[i]=residue(m,m*s-e,n,g[i],inv[i]);if(dl[i]<1)return 0; int lim=s-ceildiv(e,m-n); if(mode>=3){int u=f.n[(i+1)%3],v=f.n[(i+2)%3]; if(u>v)swap(u,v); int delta=f.N-m*f.d+e; while(dl[i]<=lim){int D=dl[i], ext=(v-u)*min(u,D); int edges=min({u*v-m,u*D,(u*D+ext)/2,D*(D+1)/2}); if(delta<=(n-2)*edges)break; dl[i]+=n/g[i];}} if(dl[i]>lim)return 0;sum+=dl[i];}return min(mu0,f.d-1-ceildiv(sum,2));}
 // mode=1: pure-arm rank divisibility, mode=2: additional mixed-prefix primitive degree
 bool good(int e,int mu,const array<int,3>& dl,int mode)const {int q=f.d-mu,ep=e-mu;if(ep<0)return false;int delta=f.N-m*f.d+e;if(delta<=0)return false;int sum=0;for(int i=0;i<3;i++){int n=f.n[i],s=f.d-n,h=gm[i],j=m-1-n;int lo=max({1,n-mu,ceildiv(delta+q,K[i]+1)});int hi=min(n,q-dl[i]);int v=(hi>=0)?hi/h*h:-1;for(;v>=lo;v-=h){if(mode==1||mode==3)break;int D=ep+n-v;if(j==0){if(D==0)break;continue;}int dp=residue(m-1,(m-1)*s-D,n,h,invprev[i]);if(dp>=1&&dp<=s-ceildiv(D,j))break;}if(v<lo)return false;sum+=v;}return sum>=q+2;}
};
int calc(const F& f,int mode){int a=f.n[0],b=f.n[1],c=f.n[2];if(f.r<=c)return 0;int E=f.d*(f.d+1)/2;for(int n:f.n)E=min(E,(f.r-n)*(f.d-n-1));if(E<=f.Delta)return 0;int L=0;while((L+1)*(L+2)/2<=E)++L;int start=max(c,f.r-L);vector<int> prev(E+1,-1),next(E+1,-1),pred(E+1,-1);prev[0]=0;for(int m=start+1;m<=f.r;m++){Stage st(f,m);fill(next.begin(),next.end(),-1);fill(pred.begin(),pred.end(),-1);next[0]=0;for(int p=0;p<=E;p++)if(prev[p]>=0&&p+prev[p]+1<=E)pred[p+prev[p]+1]=max(pred[p+prev[p]+1],p);int best=-1;for(int e=1;e<=E;e++){best=max(best,pred[e]);if(m==f.r&&e<=f.Delta)continue;if(best<0||e%st.G)continue;array<int,3> dl;int up=min(e,st.upper(e,dl,mode));if(up<=0||e-best>up)continue;if(mode==0){next[e]=e-best;continue;}for(int p=best;p>=max(0,e-up);--p){if(prev[p]<0||p+prev[p]+1>e)continue;int mu=e-p;if(st.good(e,mu,dl,mode)){next[e]=mu;break;}}}prev.swap(next);}for(int e=E;e>f.Delta;--e)if(prev[e]>=0)return e-f.Delta;return 0;}
int main(int argc,char**argv){int A=argc>1?atoi(argv[1]):12,B=argc>2?atoi(argv[2]):18,C=argc>3?atoi(argv[3]):40;int count=0,skip=0,imp=0,zero0=0,zero1=0,maxdiff=0;long long sums[2]={};array<int,3> best{};for(int a=5;a<=A;a++)for(int b=a;b<=B;b++)for(int c=b;c<=min(C,(a-1)*(b-1));c++){F f(a,b,c);if(a*b-f.r==a+b-2){skip++;continue;}int x=calc(f,1),y=x?calc(f,3):0;assert(0<=y&&y<=x);count++;sums[0]+=x;sums[1]+=y;zero0+=x==0;imp+=y<x;zero1+=y==0;if(x>0&&y==0)cout<<"NEW_ZERO "<<a<<" "<<b<<" "<<c<<" "<<x<<"\n";if(x-y>maxdiff){maxdiff=x-y;best={a,b,c};}}cout<<"range "<<A<<" "<<B<<" "<<C<<" compared "<<count<<" boundary_skipped "<<skip<<" baseline_zero "<<zero0<<" new_zero "<<zero1<<" improved "<<imp<<" sums "<<sums[0]<<" "<<sums[1]<<" max_reduction "<<maxdiff<<" at "<<best[0]<<" "<<best[1]<<" "<<best[2]<<"\n";}
