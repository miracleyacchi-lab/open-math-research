#include <cstdint>
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <tuple>
#include <vector>
using namespace std;
struct Node {int val,t,h,m,d; int enc()const{return t+64*h;}};
vector<Node>opts[65][65];
const vector<Node>& get(int m,int d){
 auto&v=opts[m][d]; if(v.empty()){
 for(int t=0;t<=d;t++)for(int h=0;h<=(t?d-t:0);h++){
  v.push_back({t*(m+d-t-2*h),t,h,m,d});}
 sort(v.begin(),v.end(),[](Node a,Node b){return a.val<b.val;});
 } return v;
}
struct Rec{int k,e,X,room,id,d0,n0;vector<Node>const*o;};
bool fits(const Rec&v,const Node&L,const Node&R){
 int e=v.e,k=v.k;
 int K=v.k,E=v.e;
 for(int mode=0;mode<2;mode++){
  E=e-(mode?0:v.n0);
  K=k-(mode&&v.n0?v.d0+1:0);
  if(L.m>E||R.m>E||K<1)continue;
  int lv[]={L.h,L.m-L.t,L.m},lw[]={L.d+1,L.d-L.t+1,L.h+1};
  int rv[]={R.t,R.m-R.h,R.m},rw[]={R.d-R.h+1,R.t+1,1};
  if((L.h&&L.d+1>K)||L.d-L.t+1>K||L.h+1>K||(R.t&&R.d-R.h+1>K)||R.t+1>K) continue;
  bool ok=true;
  for(int i=0;i<3;i++)for(int j=0;j<3;j++)
   if(lv[i]+rv[j]>E&&lw[i]+rw[j]>K)ok=false;
  if(ok)return true;
 }return false;
}
bool trial(int a,int b,int c,int r,int f,int q,int s,int w,int mode, vector<int>&res) {
 // independent λ: i→i+w. At g, donors g-s, g-s+q, g-w.
 if(s==f||s==q||(s+a-f)%a==q||s==0||q==0||w==f||w==s||w==(s+a-q)%a||!w)return false;
 int m[65],d[65],n[65],h[65];
 for(int i=0;i<a;i++)m[i]=(i+1)*r/a-i*r/a;
 bool pos=false;
 for(int i=0;i<a;i++){
  d[i]=m[i]+m[(i+f)%a]-b;if(d[i]<0)return false;
  n[i]= mode==0?m[i]-d[i]-1:mode==1?d[i]+1:mode==2?m[i]/2:mode==3?m[i]-d[i]-2:mode==4?d[i]+2:mode==5?m[i]-d[i]-3:mode==6?d[i]+3:mode==7?m[i]-d[i]-4:mode==8? d[i]+4:mode==9?(i%2?d[i]+1:0):mode==10?(i%2?0:d[i]+1):mode==11?(m[i]%2?d[i]+1:0):mode==12?(m[i]%2?0:d[i]+1):0;
  if(n[i]<=d[i]||n[i]+d[i]>=m[i])n[i]=0;
  h[i]=m[i]-n[i]; if(n[i])pos=true;
 }
 if(!pos)return false;
 vector<Rec>B;
 int sum=r*(a+b+c-2)-a*b*c,credit=0;
 for(int j=0;j<a;j++){
  int i=j*q%a,g=(i+s+a-q)%a,p=(g+a-f)%a,x=(g+a-w)%a;
  int k=b-m[g],e=c-m[g]-m[p];
  if(k<=0||e<=0||h[i]>e||h[(i+a-q)%a]>e||n[x]>e||(n[x]&&d[x]+1>k))return false;
  int X=k*e-r+m[g]+m[p]-n[x]*d[x];
  int room=h[i]*d[i]-max(0,X);credit+=room;
  B.push_back({k,e,X,room,i,d[x],n[x],&get(h[i],d[i])});
 }
 if(credit<0)return false;
 vector<int>lo(a),hi(a);
 for(int i=0;i<a;i++)hi[i]=B[i].o->back().val;
 for(int t=0;t<a+1;t++)for(int i=0;i<a;i++){
   int p=(i+a-1)%a;hi[i]=min(hi[i],hi[p]+B[i].room);
   lo[p]=max(lo[p],lo[i]-B[i].room);
   if(hi[i]<lo[i]||hi[p]<lo[p])return false;
 }
 int lim=INT32_MAX,best=0;
 for(int i=0;i<a;i++) {
  int cnt=0;for(auto&x:*B[i].o)if(x.val>=lo[i]&&x.val<=hi[i])cnt++;
  if(!cnt)return false;
  if(cnt<lim){lim=cnt;best=i;}
 }
 rotate(B.begin(),B.begin()+best,B.end());
 rotate(lo.begin(),lo.begin()+best,lo.end());rotate(hi.begin(),hi.begin()+best,hi.end());
 vector<vector<pair<Node,int>>> dp(a);
 for(auto init:*B[0].o){
  if(init.val<lo[0]||init.val>hi[0])continue;
  dp[0]={{init,-1}};
  bool bad=false;
  for(int i=1;i<a;i++){
   auto&pr=dp[i-1];auto&cur=dp[i];cur.clear();
   for(auto L:*B[i].o){
    if(L.val<lo[i])continue;
    if(L.val>hi[i]||L.val>pr.back().first.val+B[i].room)break;
    int j=upper_bound(pr.begin(),pr.end(),L.val+credit-B[i].room,[](int val,const pair<Node,int>&p){return val<p.first.val;})-pr.begin();
    while(j>0){j--;auto R=pr[j].first;
     if(L.val>R.val+B[i].room)break;
     if(fits(B[i],L,R)){cur.push_back({L,j});break;}
    }
   }
   if(cur.empty()){bad=true;break;}
  }
  if(bad)continue;
  for(int j=(int)dp.back().size()-1;j>=0;j--){
   auto R=dp.back()[j].first;if(init.val>R.val+B[0].room)break;
   if(fits(B[0],init,R)){
    res.assign(a,0);
    int k=j;
    for(int i=a-1;i>=0;i--){auto node=dp[i][k];res[B[i].id]=n[B[i].id]*4096+node.first.enc();k=node.second;}
    return true;
   }
  }
 }
 return false;
}
int main(int argc,char**argv){
 int depth=argc>1?atoi(argv[1]):0;
 int a,b,c;
 while(cin>>a>>b>>c){
  int r=(a*b*c+a+b+c-3)/(a+b+c-2);vector<int>out;bool ok=false;
  for(int tr=(depth==4);tr<=(depth==4)&&!ok;tr++){
   int x=tr?b:a,y=tr?a:b;
   for(int f=(depth==4?1:2);f<=(depth==4?1:2)&&!ok;f++){
   int mi[65],de[65],slack=r*(x+y+c-2)-x*y*c;
   bool active=false;
   for(int i=0;i<x;i++)mi[i]=(i+1)*r/x-i*r/x;
   for(int i=0;i<x;i++){
    de[i]=mi[i]+mi[(i+f)%x]-y;
    if(mi[i]>=2*de[i]+2)active=true;
    int p=mi[(i+x-f)%x],n=mi[i];
    slack+=min(0,(y-n)*(c-n-p)-r+n+p);
   }
   if(slack<0||!active)continue;

   for(int q=(depth==4?2:1);q<=min(depth==4?5:x-1,x-1)&&!ok;q++)if(gcd(q,x)==1)
   for(int mode=0;mode<=(depth==0?4:12)&&!ok;mode++)
   for(int s=1;s<x&&!ok;s++)if(s!=f&&s!=q&&(s+x-f)%x!=q)
   for(int w=1;w<x&&!ok;w++){
    if(trial(x,y,c,r,f,q,s,w,mode,out)){
     cout<<a<<" "<<b<<" "<<c<<" "<<tr<<" "<<f<<" "<<q<<" "<<s<<" "<<w;
     for(int z:out)cout<<" "<<z;cout<<endl;ok=true;
    }
   }
  }
  }
  if(!ok)cout<<a<<" "<<b<<" "<<c<<" -1"<<endl;
 }
}
