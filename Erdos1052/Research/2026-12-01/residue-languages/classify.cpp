#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
struct Graph {
 int nmod=1,period=1,n; vector<int> V,idx; vector<vector<int>> out,in;
 static int pow2(int h,int m){long long x=1,b=2;while(h){if(h&1)x=x*b%m;b=b*b%m;h>>=1;}return int(x);}
 Graph(vector<int> ps) {for(int p:ps){nmod*=p;int o=1;while(pow2(o,p)!=1)o++;period=lcm(period,o);}idx.assign(nmod,-1);for(int x=0;x<nmod;x++){bool ok=true;for(int p:ps)if(x%p==0||x%p==p-1)ok=false;if(ok){idx[x]=V.size();V.push_back(x);}}n=V.size();out.resize(period);in.resize(period);for(int h=1;h<period;h+=2){out[h].assign(n,-1);in[h].assign(n,-1);long long m=pow2(h,nmod);for(int i=0;i<n;i++){int j=idx[(m*V[i]+nmod-1)%nmod];out[h][i]=j;if(j>=0){assert(in[h][j]==-1);in[h][j]=i;}}}cerr<<"modulus "<<nmod<<" period "<<period<<" states "<<n<<'\n';}
 // Iterative Kosaraju. Directly check rank and internal edges for every positive graph.
 bool good(const vector<int>& hs, vector<int>* sizes=nullptr){int k=hs.size(); vector<const int*> O,I;for(int h:hs){O.push_back(out[h].data());I.push_back(in[h].data());}
 vector<uint8_t> seen(n,0);vector<int> order;order.reserve(n);vector<pair<int,int>> dfs;dfs.reserve(n);
 for(int x=0;x<n;x++)if(!seen[x]){seen[x]=1;dfs.push_back({x,0});while(!dfs.empty()){auto &f=dfs.back();if(f.second==k){order.push_back(f.first);dfs.pop_back();continue;}int y=O[f.second++][f.first];if(y>=0&&!seen[y]){seen[y]=1;dfs.push_back({y,0});}}}
 vector<int> c(n,-1),S;vector<int> comps;S.reserve(n);int id=0;
 for(auto it=order.rbegin();it!=order.rend();++it){int x=*it;if(c[x]>=0)continue;c[x]=id;S.push_back(x);int size=0;while(!S.empty()){int u=S.back();S.pop_back();size++;for(auto p:I){int y=p[u];if(y>=0&&c[y]<0){c[y]=id;S.push_back(y);}}}comps.push_back(size);id++;}
 vector<int> cyclic(id,0);
 for(int x=0;x<n;x++){int deg=0;for(auto p:O){int y=p[x];if(y>=0){assert(c[x]<=c[y]);if(c[x]==c[y])deg++;}}if(deg>1)return false;if(deg==1)cyclic[c[x]]++;}
 for(int i=0;i<id;i++){if(cyclic[i]){assert(cyclic[i]==comps[i]);if(sizes)sizes->push_back(comps[i]);}else assert(comps[i]==1);}if(sizes)sort(sizes->begin(),sizes->end());return true;}
};
int main(int argc,char**argv){string mode=argc>1?argv[1]:"120";vector<int> ps={7,11,13,17};if(mode=="360")ps.push_back(19);Graph G(ps);int tested=0,passed=0;for(int c:{1,3}){vector<int> hs;for(int h=c;h<G.period;h+=4)hs.push_back(h);int n=hs.size();vector<vector<bool>> ok(n,vector<bool>(n,false));int pair=0,triple=0,quad=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){tested++;if(G.good({hs[i],hs[j]})){ok[i][j]=true;pair++;passed++;cout<<"2,"<<hs[i]<<","<<hs[j]<<"\n";}}cerr<<"class "<<c<<" pairs "<<pair<<'/'<<n*(n-1)/2<<'\n';if(mode=="120"){for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(ok[i][j])for(int k=j+1;k<n;k++)if(ok[i][k]&&ok[j][k]){tested++;if(G.good({hs[i],hs[j],hs[k]})){triple++;cout<<"3,"<<hs[i]<<","<<hs[j]<<","<<hs[k]<<"\n";for(int l=k+1;l<n;l++)if(ok[i][l]&&ok[j][l]&&ok[k][l]){tested++;if(G.good({hs[i],hs[j],hs[k],hs[l]})){quad++;cout<<"4,"<<hs[i]<<","<<hs[j]<<","<<hs[k]<<","<<hs[l]<<"\n";}}}}cerr<<"class "<<c<<" triples "<<triple<<" quads "<<quad<<'\n';}}cerr<<"tested "<<tested<<" pair_passed "<<passed<<'\n';}
