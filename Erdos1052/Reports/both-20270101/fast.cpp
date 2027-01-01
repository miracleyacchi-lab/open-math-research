#include <gmpxx.h>
#include <iostream>
#include <vector>
#include <cmath>
#include <stdexcept>
using namespace std;
using Z=mpz_class;
using U=unsigned long;
vector<Z> th{1};
U nodes=0;
bool possible(U n){
 for(U d=3;d<=n/d && d<2000;d+=2)if(n%d==0)return false;
 return true;
}
void go(U last,const vector<U>&u,int h,int b,const Z&D){
 ++nodes;
 if(D<=0)return;
 if(b>=97&&D==1&&h==1+b%2)throw runtime_error("inspect terminal");
 if(h<=1)return;
 if(b>=int(th.size()))throw runtime_error("power");
 Z bound=h+h*th[b]/D;
 if(bound<=last)return;
 if(bound>=(Z(1)<<61))throw runtime_error("size");
 U top=bound.get_ui()+1;
 int jmax=0;
 while(2*th[jmax+1]<=top)++jmax;
 int e=b+jmax;
 for(int l=h-1;l>1&&e<97;--l)e=2*e+32-__builtin_clz((unsigned)l);
 if(e<97)return;
 vector<U> vs{1};
 for(U x:u){
   size_t n=vs.size();
   for(size_t i=0;i<n;++i)if(vs[i]<=top/2/x)vs.push_back(vs[i]*x);
 }
 for(U v:vs)for(int i=1;i<h&&v<=(top>>i);++i){
   U z=v<<i;
   for(int j=0;z<=top;++j,z*=3){
      if(z-1<=last||!possible(z-1))continue;
      Z delta=D*th[j]-(D+th[b])/(v<<i);
      if(delta<=0)continue;
      vector<U>w;
      for(U x:u)if(v%x)w.push_back(x);
      w.push_back(z-1);
      go(z-1,w,h-i,b+j,delta);
   }
 }
}
int main(int argc,char**argv){
 for(int j=0;j<256;++j)th.push_back(th.back()*3);
 for(int d=1;d<=stoi(argv[1]);++d){
  nodes=0;int H=mpz_sizeinbase(th.at(d).get_mpz_t(),2);
  go(3,{},H,d,(Z(1)<<H)-th[d]);
  cout<<d<<" "<<nodes<<endl;
 }
}
