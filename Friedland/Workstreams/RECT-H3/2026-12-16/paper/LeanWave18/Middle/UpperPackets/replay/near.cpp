// Untrusted integer witness search for cyclic two-packet routes; all results
// have to be checked by the corresponding Lean checker before use.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <tuple>
#include <vector>
using namespace std;
struct Node {
  int value,t,p,n,d,m;
  int encode() const {return t+64*n;}
};
vector<Node> options[65][65];
const vector<Node>& getnodes(int m,int d) {
  auto &v=options[m][d];
  if (v.empty()) {
    for(int n=0;n+d<m;n++) {
      if (n && n<=d)continue;
      for(int t=0;t<=d;t++) {
        v.push_back({t*(d+m-n-t),t,m-n,n,d,m});
      }
    }
    sort(v.begin(),v.end(),[](Node a,Node b){return a.value<b.value;});
  }
  return v;
}
struct Block { int k,e,X,room,at; const vector<Node>* opts; };
bool fits(Node P,Node V,int k,int e) {
  int u=V.p-V.t,d=V.d,t=V.t,n=V.n,D=P.d,T=P.t,S=P.p;
  if (P.p<=e && u<=e && n<=e && d-t+1+d+1+D+1<=k) return true;
  if(P.p>e || u+n>e || d-t+1>k || (n!=0 && d+1>k) || (T!=0 && D+1>k) || T+1>k)return false;
  if (S+u+n>e && T+d-t+2>k)return false;
  if (S+n>e && T+d+2>k)return false;
  if (T+u+n>e && D+d-t+2>k)return false;
  if (T+n>e && D+d+2>k)return false;
  return true;
}
bool find_plan(int a,int b,int c,int r,int f,int q,int s,vector<int> &code) {
  // Full target +f. The donor order has step +q. Secondary target +s.
  // Primary target +s-q. All four participants must be distinct at each receiver.
  if(s==f || s==q || (s+a-f)%a==q || s==0 || q==0)return false;
  int m[66];
  for (int i=0;i<a;i++)m[i]=(i+1)*r/a-i*r/a;
  vector<Block> B;
  int sum=0;
  for(int h=0;h<a;h++){
    int i=h*q%a, g=(i+s+a-q)%a, j=(i+f)%a, p=(g+a-f)%a;
    int k=b-m[g],e=c-m[g]-m[p],d=m[i]+m[j]-b;
    int X=k*e-r+m[g]+m[p];
    if (m[g]+m[p]<b || e<=0 || d<0 || d>=m[i] || k<=0 || m[i]>=64)return false;
    if (m[i]-d>2*e)return false;
    auto &v=getnodes(m[i],d);
    int room=m[i]*d-X;
    sum+=room;
    B.push_back({k,e,X,room,i,&v});
  }
  if(sum<0)return false;
  // Remove impossible weighted intervals around the cycle by a cheap propagation.
  vector<int> lo(a),hi(a),front(a);
  int best=0,lim=2147483647;
  for (int i=0;i<a;i++)hi[i]=B[i].opts->back().value;
  for(int t=0;t<a+1;t++)for(int i=0;i<a;i++){
    int p=(i+a-1)%a;
    hi[i]=min(hi[i],hi[p]+B[i].room);
    lo[p]=max(lo[p],lo[i]-B[i].room);
    if (hi[i]<lo[i]||hi[p]<lo[p])return false;
  }
  for(int i=0;i<a;i++) {
    int cnt=0;
    for(auto &x:*B[i].opts) if (x.value>=lo[i]&&x.value<=hi[i]) cnt++;
    if(cnt<lim){lim=cnt;best=i;}
    if(!cnt)return false;
  }
  rotate(B.begin(),B.begin()+best,B.end());
  rotate(lo.begin(),lo.begin()+best,lo.end());
  rotate(hi.begin(),hi.begin()+best,hi.end());
  vector<vector<pair<Node,int>>> history(a);
  for(auto init:*B[0].opts){
    if (init.value<lo[0] || init.value>hi[0])continue;
    history[0]={{init,-1}};
    bool bad=false;
    for(int i=1;i<a;i++){
      auto &pr=history[i-1],&cur=history[i];cur.clear();
      for(auto v:*B[i].opts){
        if (v.value<lo[i])continue;
        if (v.value>hi[i] || v.value>pr.back().first.value+B[i].room) break;
        for(int j=(int)pr.size()-1;j>=0;j--){
          auto P=pr[j].first;
          if(v.value>P.value+B[i].room)break;
          if(fits(P,v,B[i].k,B[i].e)){cur.push_back({v,j});break;}
        }
      }
      if(cur.empty()){bad=true;break;}
    }
    if(bad)continue;
    for(int k=(int)history.back().size()-1;k>=0;k--){
      auto last=history.back()[k].first;
      if(init.value>last.value+B[0].room)break;
      if(fits(last,init,B[0].k,B[0].e)){
        int pos=k;
        code.resize(a);
        for(int i=a-1;i>=0;i--){
          code[B[i].at]=history[i][pos].first.encode();pos=history[i][pos].second;
        }
        return true;
      }
    }
  }
  return false;
}
bool findone(int a,int b,int c,int r,int type,int sh,int& f,int& q,int& s,vector<int>&out){
  if (type)swap(a,b);
  for(f=2;f<=2;f++){
    for(q=1;q<=min(a-1,sh>=2?a-1:1);q++){
      if(gcd(q,a)!=1)continue;
      for(s=4;s<=6;s++){
        if(find_plan(a,b,c,r,f,q,s,out))return true;
      }
      if(sh>=2)for(s=1;s<=2;s++)if(find_plan(a,b,c,r,f,q,s,out))return true;
    }
  }
  return false;
}
int main(int argc,char**argv) {
  int depth=argc>1?atoi(argv[1]):1;
  int a,b,c;
  while(cin>>a>>b>>c) {
    int r=(a*b*c+a+b+c-3)/(a+b+c-2);
    int q,f,s;vector<int> code;
    bool ok=false;
    // Alternative orientations incur more checking; favour the native one.
    for(int stage=depth;stage<=depth&&!ok;stage++)
      for(int tr=0;tr<=0&&!ok;tr++)
        if(findone(a,b,c,r,tr,stage,f,q,s,code)){
          cout<<a<<" "<<b<<" "<<c<<" "<<tr<<" "<<f<<" "<<q<<" "<<s;
          for(int z:code)cout<<" "<<z;
          cout<<"\n";
          ok=true;
        }
    if(!ok)cout<<a<<" "<<b<<" "<<c<<" -1\n";
  }
}
