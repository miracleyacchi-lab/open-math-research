#include <iostream>
#include <vector>
#include <numeric>
#include <cstdint>
#include <cassert>
#include <algorithm>
using namespace std;
// Odd states 0<r<D, gcd(r,D)=1, transition t=m*r-D, odd 0<t<D,
// m=2^h 5^w with h>=1,w>=0,h+w odd.
// Edges generated in reverse using h=v2(t+D), w<=v5(t+D).
template<class F> void pred(int t,int D,F f){
  int x=t+D, h=0;
  while(!(x&1)){x>>=1;h++;}
  int w=0;
  while(true){
    if((h+w)&1){assert(x>0 && x<D && (x&1));f(x);}
    if(x%5)break;
    x/=5;w++;
  }
}
int main(){
 int b;
 while(cin>>b){
  int D=939*b;assert(D%2 && D%5);
  vector<uint8_t> deg(D,0),ok(D,0);
  vector<uint32_t> height(D,0);
  long long edges=0; int states=0;
  for(int t=1;t<D;t+=2) if(gcd(t,D)==1){
    ok[t]=1;states++;
    pred(t,D,[&](int r){assert(gcd(r,D)==1 && deg[r]<250);deg[r]++;edges++;});
  }
  vector<int> queue;queue.reserve(states);
  for(int r=1;r<D;r+=2) if(ok[r] && !deg[r])queue.push_back(r);
  for(size_t head=0;head<queue.size();head++){
    int t=queue[head];
    pred(t,D,[&](int r){
      assert(deg[r]>0);
      unsigned m=(t+D)/r, cost=0, mm=m-1;
      while(mm){mm>>=1;cost++;}
      height[r]=max(height[r],height[t]+cost);
      if(!--deg[r])queue.push_back(r);
    });
  }
  int remain=states-(int)queue.size(),branch=0;
  for(int r=1;r<D;r+=2)if(deg[r]>1)branch++;
  cout<<b<<" "<<D<<" "<<states<<" "<<edges<<" "<<remain<<" "<<branch<<" "<<*max_element(height.begin(),height.end())<<"\n";
 }
}
