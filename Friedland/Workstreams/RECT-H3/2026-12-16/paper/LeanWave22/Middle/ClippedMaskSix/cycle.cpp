#include <algorithm>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <tuple>
#include <vector>
#include <cstdint>
using namespace std;
using Mask=uint64_t;
struct State {
 int m,d,v;
 Mask x;
 vector<pair<int,int>> left,right;
};
const vector<State>& states(int m,int d) {
 static map<pair<int,int>,vector<State>> cache;
 auto id=make_pair(m,d);
 if(cache.count(id))return cache[id];
 auto &out=cache[id];
 set<Mask> xs;
 if(d<=9)for(Mask x=0;x<(Mask(1)<<d);x++)xs.insert(x);
 else {
  for(int t=0;t<=d;t++)for(int h=0;h<=d-t;h++)
   xs.insert(((Mask(1)<<t)-1)<<h);
  mt19937_64 rng(7377*m+19957*d);
  for(int q=0;q<150;q++)xs.insert(rng()&((Mask(1)<<d)-1));
  // Add a representative for each reachable total and its coordinate reversal.
  vector<Mask> v(m*d+1,~Mask(0));v[0]=0;
  for(int h=0;h<d;h++){
   int w=m+d-1-2*h;
   for(int t=m*d;t>=w;t--)if(v[t]==~Mask(0)&&v[t-w]!=~Mask(0))v[t]=v[t-w]|(Mask(1)<<h);
  }
  for(Mask x:v)if(x!=~Mask(0))xs.insert(x);
 }
 for(Mask x:xs){
  State s{m,d,0,x,{},{}};
  for(int i=0;i<m;i++){
   int j=min(i,d),v=__builtin_popcountll(x&((Mask(1)<<j)-1));
   if(i<d&&((x>>i)&1))v+=d-i;
   s.v+=v;s.left.push_back({d+1-v,i});s.right.push_back({1+v,i});
  }
  sort(s.left.rbegin(),s.left.rend());sort(s.right.begin(),s.right.end());out.push_back(s);
 }
 sort(out.begin(),out.end(),[](auto&l,auto&r){return l.v<r.v;});
 return out;
}
bool fit(const State& L,const State& R,int e,int k,int s) {
 // The dominance bound is exact for this specified sorted overlay.
 if(s<0)return false;
 for(int z=0;z<e;z++){
  int x=(z<L.m?L.left[z].first:0)+(z>=e-R.m?R.right[z-e+R.m].first:0);
  if(x>k){s-=x-k;if(s<0)return false;}
 }
 return true;
}
struct Plan{vector<Mask> masks;vector<vector<int>> left,right;};
bool trial(int a,int b,int c,int r,const vector<int>&m,int f,int q,int s,Plan&plan,int cap) {
 vector<int>D(a),E(a),K(a),X(a),raw(a),seen(a);
 vector<const vector<State>*> A(a);
 for(int i=0;i<a;i++) {
  D[i]=m[i]+m[(i+f)%a]-b;
  if(D[i]<0||D[i]>=m[i])return false;
  int g=(i+s)%a,p=(g+a-f)%a;
  E[i]=c-m[g]-m[p];K[i]=b-m[g];
  if(E[i]<max(m[i],m[(i+q)%a])||K[i]<2||m[g]+m[p]<b)return false;
  X[i]=max(0,K[i]*E[i]-r+m[g]+m[p]);
 }
 for(int i=0;i<a;i++) {
  int j=(i+q)%a;
  raw[i]=m[j]*D[j]-X[i];
  A[i]=&states(m[i],D[i]);
 }
 plan.masks.assign(a,0);plan.left.assign(a,{});plan.right.assign(a,{});
 vector<const State*> chosen(a,nullptr);
 for(int j0=0;j0<a;j0++){
  if(seen[j0])continue;
  vector<int>C;int i0=j0;
  while(!seen[i0]){seen[i0]=1;C.push_back(i0);i0=(i0+q)%a;}
  int n=int(C.size()),slack=0;
  for(int i:C)slack+=raw[i];
  if(slack<0)return false;
  vector<int>lo(a,0),hi(a);
  for(int i:C)hi[i]=m[i]*D[i];
  for(int z=0;z<=n;z++)for(int i:C){
   int j=(i+q)%a,d=raw[i];
   hi[j]=min(hi[j],hi[i]+d);lo[i]=max(lo[i],lo[j]-d);
   hi[i]=min(hi[i],hi[j]-d+slack);lo[j]=max(lo[j],lo[i]+d-slack);
   if(lo[i]>hi[i]||lo[j]>hi[j])return false;
  }
  vector<vector<int>> ix(a);
  int start=0;
  for(int l=0;l<n;l++){
   int i=C[l];
   for(int t=0;t<int(A[i]->size());t++){int v=A[i]->at(t).v;if(lo[i]<=v&&v<=hi[i])ix[i].push_back(t);}
   if(ix[i].empty())return false;
   if(ix[i].size()<ix[C[start]].size())start=l;
  }
  rotate(C.begin(),C.begin()+start,C.end());
  int budget=cap;
  int h=C[0]; vector<vector<int>> adj(a),back;
  bool found=false;
  for(int u:ix[h]){
   vector<int> reached{u};
   back.assign(n,{});
   bool fail=false;
   for(int z=1;z<n;z++){
    int i=C[z-1],j=C[z];vector<int> cur;
    auto&src=*A[i];auto&dst=*A[j];
    auto &parent=back[z];parent.assign(dst.size(),-1);
    for(int x:ix[j]){
     const auto &L=dst[x];int l=L.v-raw[i],h=l+slack;
     auto jt=lower_bound(reached.begin(),reached.end(),l,[&](int a,int v){return src[a].v<v;});
     while(jt!=reached.end()&&src[*jt].v<=h){
      if(--budget<0)return false;
      if(fit(L,src[*jt],E[i],K[i],raw[i]+src[*jt].v-L.v)){
       parent[x]=*jt;cur.push_back(x);break;
      }
      jt++;
     }
    }
    if(cur.empty()){fail=true;break;}
    reached=move(cur);
   }
   if(fail)continue;
   int last=C.back();
   for(int l:reached)
    if(fit(A[h]->at(u),A[last]->at(l),E[last],K[last],raw[last]+A[last]->at(l).v-A[h]->at(u).v)){
     int k=l;
     for(int z=n-1;z>=0;z--){
      chosen[C[z]]=&A[C[z]]->at(k);
      if(z)k=back[z][k];
     }
     found=true;break;
    }
   if(found)break;
  }
  if(!found)return false;
 }
 for(int i=0;i<a;i++){
  auto&l=*chosen[(i+q)%a];auto&r=*chosen[i];
  plan.masks[i]=r.x;
  plan.left[i].assign(l.m,0);plan.right[i].assign(r.m,0);
  for(int z=0;z<l.m;z++)plan.left[i][l.left[z].second]=z;
  for(int z=0;z<r.m;z++)plan.right[i][r.right[z].second]=z+E[i]-r.m;
 }
 return true;
}
void seqout(const vector<int>&v){cout<<'[';for(int i=0;i<int(v.size());i++){if(i)cout<<',';cout<<v[i];}cout<<']';}
int main(int argc,char**argv) {
 int x,y,c,bound=argc>1?atoi(argv[1]):1000;
 while(cin>>x>>y>>c){
  int l=x+y-2,r=(x*y*c+l+c-1)/(l+c);bool done=false;
  for(int tr=0;tr<2&&!done;tr++){
   int a=tr?y:x,b=tr?x:y;
   vector<int> m(a);for(int i=0;i<a;i++)m[i]=(i+1)*r/a-i*r/a;
   vector<tuple<int,int,int>> fs;
   for(int f=1;f<a;f++)for(int q=1;q<a;q++)for(int s=1;s<a;s++)
    if(s!=f&&s!=q&&(s+a-f)%a!=q)fs.push_back({f,q,s});
   mt19937 rng(x*1000000+y*1000+c);shuffle(fs.begin(),fs.end(),rng);
   int n=min((int)fs.size(),bound);
   for(int h=0;h<n;h++){
    auto [f,q,s]=fs[h];Plan p;
    if(!trial(a,b,c,r,m,f,q,s,p,40000))continue;
    cout<<'['<<x<<','<<y<<','<<c<<','<<tr<<','<<f<<','<<q<<','<<s<<",[";
    for(int i=0;i<a;i++){
     if(i)cout<<',';
     cout<<'['<<p.masks[i]<<',';seqout(p.left[i]);cout<<',';seqout(p.right[i]);cout<<']';
    }
    cout<<"]]" <<endl;done=true;break;
   }
  }
  if(!done)cout<<'['<<x<<','<<y<<','<<c<<']'<<endl;
 }
}
