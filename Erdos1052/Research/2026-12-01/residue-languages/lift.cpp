#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using Edge=array<int,2>;
static int power(int h,int p){long long v=1,b=2;while(h){if(h&1)v=v*b%p;b=b*b%p;h>>=1;}return v;}
static bool prime(int p){if(p<2)return false;for(int d=2;d*d<=p;d++)if(p%d==0)return false;return true;}
// Retain internal arcs only in branching SCCs. Other cyclic SCCs are simple
// directed cycles and stay deterministic after any further residue lifting.
static vector<Edge> prune(const vector<Edge>& out,int r){int n=out.size();vector<Edge> in(n,Edge{-1,-1});for(int i=0;i<n;i++)for(int l=0;l<2;l++){int w=out[i][l];if(w>=0){assert(in[w][l]<0);in[w][l]=i;}}
 vector<uint8_t> seen(n);vector<int> order;order.reserve(n);vector<pair<int,int>> dfs;for(int i=0;i<n;i++)if(!seen[i]){seen[i]=1;dfs.push_back({i,0});while(!dfs.empty()){auto &f=dfs.back();if(f.second==2){order.push_back(f.first);dfs.pop_back();continue;}int w=out[f.first][f.second++];if(w>=0&&!seen[w]){seen[w]=1;dfs.push_back({w,0});}}}
 vector<int> c(n,-1),stack,sizes;for(auto it=order.rbegin();it!=order.rend();++it){int v=*it;if(c[v]>=0)continue;int id=sizes.size(),size=0;c[v]=id;stack.push_back(v);while(!stack.empty()){int x=stack.back();stack.pop_back();size++;for(int l=0;l<2;l++){int w=in[x][l];if(w>=0&&c[w]<0){c[w]=id;stack.push_back(w);}}}sizes.push_back(size);}
 vector<int> cyclic(sizes.size()),branch(sizes.size());long long edges=0;for(int v=0;v<n;v++){int d=0;for(int w:out[v])if(w>=0){edges++;assert(c[v]<=c[w]);if(c[v]==c[w])d++;}if(d)cyclic[c[v]]++;if(d>1)branch[c[v]]=1;}
 int ns=0,bc=0,sc=0;for(size_t i=0;i<sizes.size();i++){if(branch[i]){ns+=sizes[i];bc++;}else if(cyclic[i]){assert(cyclic[i]==sizes[i]);sc++;}else assert(sizes[i]==1);}
 vector<int> ix(n,-1);int j=0;for(int v=0;v<n;v++)if(branch[c[v]])ix[v]=j++;assert(j==ns);vector<Edge> result(ns,Edge{-1,-1});for(int v=0;v<n;v++)if(ix[v]>=0)for(int l=0;l<2;l++){int w=out[v][l];if(w>=0&&c[w]==c[v])result[ix[v]][l]=ix[w];}
 cout<<"r="<<r<<" states="<<n<<" edges="<<edges<<" scc="<<sizes.size()<<" simple="<<sc<<" branching="<<bc<<" retained="<<ns<<endl;return result;}
int main(int argc,char**argv){if(argc<3)return 1;int a=stoi(argv[1]),b=stoi(argv[2]);vector<int> rs;for(int i=3;i<argc;i++){int r=stoi(argv[i]);assert(prime(r));rs.push_back(r);}if(rs.empty())rs={7,11,13,17,19,31,41,73,151,241};int T=1;vector<Edge> g(1,Edge{0,0});cout<<"pair="<<a<<","<<b<<endl;for(int r:rs){assert(power(360,r)==1);long long n=1LL*g.size()*(r-2);if(n>6000000){cout<<"SKIP_SIZE r="<<r<<" requested="<<n<<endl;continue;}vector<Edge> out(n,Edge{-1,-1});int mul[2]={power(a,r),power(b,r)};for(size_t v=0;v<g.size();v++)for(int x=1;x<=r-2;x++)for(int l=0;l<2;l++){int w=g[v][l];int y=(mul[l]*x+r-1)%r;if(w>=0&&y>=1&&y<=r-2)out[v*(r-2)+x-1][l]=w*(r-2)+y-1;}g=prune(out,r);if(g.empty()){cout<<"DETERMINISTIC_RECURRENT_CERTIFIED"<<endl;return 0;}}cout<<"NOT_CERTIFIED"<<endl;}
