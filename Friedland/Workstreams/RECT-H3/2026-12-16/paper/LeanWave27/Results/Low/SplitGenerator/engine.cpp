#include <bits/stdc++.h>
using namespace std;
using K = array<int,7>;
using P = array<int,3>;
K canon(int a,int b,int c,int r,int x,int y,int z){
 pair<int,int> v[3]={{a,x},{b,y},{c,z}}; sort(v,v+3);
 return K{v[0].first,v[1].first,v[2].first,r,v[0].second,v[1].second,v[2].second};
}
ostream& operator<<(ostream& o, K k) {o<<"(";for(int i=0;i<7;i++)o<<k[i]<<(i==6?")":", ");return o;}
struct KeyHash{size_t operator()(K k)const{
 uint64_t u=0x65b048u; for(int t:k) u=(u*0x37f2dedu)^t;
 return u ^ (u>>32);
}};
inline int slack(K k){auto [a,b,c,r,x,y,z]=k;return (a+b+c-2)*r+a*x+b*y+c*z-a*b*c;}
inline bool good(K k){
 auto [a,b,c,r,x,y,z]=k;
 int s=slack(k);
 if(s<0||max({(r+x-b*c)*a,(r+y-a*c)*b,(r+z-a*b)*c})>s)return false;
 if(a==1 && x<max(0,b-r-z)*max(0,c-r-y))return false;
 return true;
}
struct D{K L,H;P p;int w,r,i,j;double score;};
unordered_map<K,D,KeyHash> yes;
unordered_set<K,KeyHash> no;
int nt=0,mt=0,limit=0,mode=0;
P pp[3]={{0,1,2},{0,2,1},{1,2,0}};
int cap;
bool solve(K k){
 if(yes.count(k))return true;
 if(no.count(k)||!good(k))return false;
 if(++nt>cap)throw 1;
 if(nt%100000==0)cerr<<" n="<<nt<<" candidates="<<mt<<" n_yes="<<yes.size()<<endl;
 int s=slack(k),R=k[3];vector<D> cand;
 for(P p:pp){
  int a=k[p[0]],b=k[p[1]],c=k[p[2]],x=k[4+p[0]],y=k[4+p[1]],z=k[4+p[2]];
  if(c<2)continue;
  int m=a+b-2;
  for(int w=c/2;w>=1;--w){
   int q=w*(a*b-R-z);
   if(m==0&& (q < -s || q>a*x+b*y)) continue;
   int l=m?max(0,(q-a*x-b*y+m-1)/m):0,h=m?min(R,(q+s)/m):R;
   for(int r=l;r<=h;r++){
    int bgt=q-m*r;
    for(int i=max(0,(bgt-b*y+a-1)/a);i<=min(x,(bgt+s)/a);i++)
     for(int j=max(0,(bgt-a*i+b-1)/b);j<=min(y,(bgt+s-a*i)/b);j++){
      K L=canon(a,b,w,r,i,j,z+R-r), H=canon(a,b,c-w,R-r,x-i,y-j,z+r);
      if(!good(L)||!good(H)||no.count(L)||no.count(H))continue;
      double bal=double(c-2*w)/c,drv=double(abs(r*c-w*R))/(c*(1+R)), dxy=double(abs(i*c-w*x))/(c*(1+x))+double(abs(j*c-w*y))/(c*(1+y));
      double score=bal+drv+dxy;
      if(mode==1)score=bal+4*drv+2*dxy;
      if(mode==2)score=bal+2*drv+dxy-0.05*min(gcd(a,b),7);
      if(mode==3)score=bal+drv+dxy+0.5*(c==k[0]&&k[0]<k[2]);
      if(L==H)score-=1;
      if(yes.count(L))score-=.1;
      if(yes.count(H))score-=.1;
      ++mt;cand.push_back({L,H,p,w,r,i,j,score});
      if(cand.size()>200000)break;
     }
   }
  }
 }
 int keep=limit&&k[2]>8?min(limit,int(cand.size())):int(cand.size());
 partial_sort(cand.begin(),cand.begin()+keep,cand.end(),[](const D& a,const D& b){return a.score<b.score;});
 for(int i=0;i<keep;i++){
  D& d=cand[i];
  if(solve(d.L)&&solve(d.H)){yes.emplace(k,d);return true;}
 }
 no.insert(k);return false;
}
set<K> done;
void show(K k,ostream& o){
 if(!done.insert(k).second)return;
 o<<k<<" = ";const auto& d=yes.at(k);
 if(d.w==0){o<<"True\n";cerr<<k<<' ';return;}
 o<<"("<<d.L<<", "<<d.H<<", (("<<d.p[0]<<", "<<d.p[1]<<", "<<d.p[2]<<"), "<<d.w<<", "<<d.r<<", "<<d.i<<", "<<d.j<<"))\n";
 show(d.L,o);show(d.H,o);
}
int main(int argc,char**argv) {
 limit=atoi(argv[1]);if(atoi(argv[2])!=0)return 1;cap=atoi(argv[3]);mode=atoi(argv[4]);
 for(K k:{K{1,1,1,0,0,0,1},K{1,1,1,0,0,1,1},K{1,1,1,1,0,0,0},K{2,2,3,0,3,3,0}})yes.emplace(k,D{});
 for(int q=5;q<argc;q++){
  int a,b,c;sscanf(argv[q],"%d-%d-%d",&a,&b,&c);int r=(a*b*c+a+b+c-3)/(a+b+c-2);
  K k={a,b,c,r,0,0,0};cerr<<k<<" start "<<clock()/1e6<<endl;nt=mt=0;done.clear();
  try{
   if(solve(k)){
    ofstream f("suffix-"+string(argv[q])+".log");show(k,f);
    cerr<<" pass "<<done.size()<<" solves="<<nt<<" ms="<<clock()/1000<<endl;
   }else cerr<<" fail "<<nt<<" ms="<<clock()/1000<<endl;
  }catch(...){cerr<<"timeout ms="<<clock()/1000<<endl;}
  if(no.size()>500000)no.clear();
 }
}
