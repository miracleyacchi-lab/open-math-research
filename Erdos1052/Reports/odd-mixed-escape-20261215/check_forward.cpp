#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
// Independent direction: build indegrees by forward multiplier ranges,
// then remove source states, as opposed to reverse generation and sink removal.
int main(){
 int b;
 while(cin>>b){
  int D=939*b;assert(D%2 && D%5);
  vector<int> mult;
  for(long long two=2,h=1;two<2LL*D;two*=2,++h)
   for(long long m=two,w=0;m<2LL*D;m*=5,++w)
    if((h+w)&1)mult.push_back((int)m);
  sort(mult.begin(),mult.end());
  vector<uint16_t> deg(D,0);
  vector<uint32_t> height(D,0);
  long long edges=0; int states=0;
  for(int m:mult){
    int lo=D/m+1,hi=(2*D-1)/m;
    for(int r=lo|1;r<=hi;r+=2)if(gcd(r,D)==1){
      int t=m*r-D;
      assert(t>0 && t<D && gcd(t,D)==1 && (t&1));
      deg[t]++;edges++;
    }
  }
  vector<int> q;
  for(int r=1;r<D;r+=2)if(gcd(r,D)==1){
    states++;
    if(!deg[r])q.push_back(r);
  }
  for(size_t i=0;i<q.size();i++){
    int r=q[i];
    for(auto it=upper_bound(mult.begin(),mult.end(),D/r);
        it!=mult.end() && *it<=(2*D-1)/r;++it){
      int t=(*it)*r-D;assert(deg[t]>0);
      unsigned mm=(*it)-1,cost=0;while(mm){mm>>=1;cost++;}
      height[t]=max(height[t],height[r]+cost);
      if(!--deg[t])q.push_back(t);
    }
  }
  cout<<b<<" "<<D<<" "<<states<<" "<<edges<<" "<<states-(int)q.size()<<" "<<*max_element(height.begin(),height.end())<<"\n";
 }
}
