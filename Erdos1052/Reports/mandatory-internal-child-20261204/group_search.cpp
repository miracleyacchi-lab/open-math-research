#include <bits/stdc++.h>
using namespace std;using U=uint64_t;
int K, X;U mask,target;struct Item{U v;int w;};vector<vector<Item>> groups,options[2];vector<vector<unsigned char>> suffix;vector<U> masks;vector<unsigned long long> calls;vector<int> bestCost;int best; unsigned long long nodes=0;bool stop=false;
void dfs(int i,U r,int cost){
 ++nodes;++calls[i];
 if(cost>=best||cost>X)return;
 int lo=suffix[i][r&masks[i]];
 if(cost+lo>=best||cost+lo>X)return;
 if(K-i<=14){best=min(best,cost+lo);cerr<<"found "<<best<<" at depth "<<i<<" nodes "<<nodes<<"\n";return;}
 for(const Item &o:options[r&1][i]){if(cost+o.w>=best||cost+o.w>X)continue;U next=((r-o.v)&(mask>>i))>>1;dfs(i+1,next,cost+o.w);}
}
int main(){int N;cin>>K>>X>>target>>N;mask=(U(1)<<K)-1;groups.resize(K);options[0].resize(K);options[1].resize(K);suffix.resize(K+1);masks.resize(K+1);calls.assign(K+1,0);for(int j=0;j<N;j++){U r;int w;cin>>r>>w;if(!r)continue;int b=__builtin_ctzll(r);groups[b].push_back({r,w});}
 for(int i=0;i<=K;i++){int l=min(K-i,14),sz=1<<l;masks[i]=sz-1;auto &d=suffix[i];d.assign(sz,127);d[0]=0;for(int j=i;j<K;j++){if(j-i>=l)break;for(auto x:groups[j]){U t=(x.v>>i)&masks[i];if(!t)continue;auto a=d;for(int v=0;v<sz;v++){int c=a[(v-t)&masks[i]]+x.w;if(c<d[v])d[v]=c;}}}}
 for(int i=0;i<K;i++){vector<Item> s{{0,0}};for(auto x:groups[i]){int n=s.size();for(int j=0;j<n;j++)if(s[j].w+x.w<=X)s.push_back({(s[j].v+(x.v>>i))&(mask>>i),s[j].w+x.w});}for(auto x:s)options[x.v&1][i].push_back(x);for(int p=0;p<2;p++)sort(options[p][i].begin(),options[p][i].end(),[](auto&a,auto&b){return a.w<b.w;});}
 best=X+1;for(int w=0;w<=X;w++){dfs(0,(target-w)&mask,w);cerr<<"root "<<w<<" best "<<best<<" nodes "<<nodes<<"\n";}
 cout<<"best "<<best<<" nodes "<<nodes<<" calls";for(auto a:calls)cout<<" "<<a;cout<<"\n";
}
