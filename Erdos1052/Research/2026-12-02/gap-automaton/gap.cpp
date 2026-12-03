#include <cstdint>
#include <iostream>
#include <algorithm>
#include <cassert>
#include <array>
#include <cstdlib>
using U=uint64_t; using U128=__uint128_t;
struct Solver {
 U D; int stop; U visits=0, checked=0, peak=0, witness=0;
 std::array<uint32_t,30> cycle{}; uint32_t unit=0, initial=0;
 uint32_t good[2][3]{}; // i parity and prefix floor(2^i*x/D) mod 3, when x_i even
 static int chi(U x){return x%5==1||x%5==4?1:2;}
 static bool bad(U x){return x%2==0 && x%3!=U(chi(x));}
 Solver(U d,int k):D(d),stop(k){
   for(int r=0;r<30;r++) if(r%5){
     unit|=1u<<r; if(!bad(r)) initial|=1u<<r;
     for(int i=0;i<2;i++) for(int c=0;c<3;c++){
       int q=((i?2:1)*(r%3)+3-(D%3)*c%3)%3;
       int ch=i?3-chi(r):chi(r);
       if(q==ch)good[i][c]|=1u<<r;
     }
   }
   for(int r=0;r<30;r++) for(int k=0;k<30;k++) cycle[r]|=1u<<((r+k)%30); // unused
 }
 // Search integer initial residues in [lo,hi], with fixed prefix c=floor(2^i*x/D).
 void go(U lo,U hi,U c,int i,uint32_t mask){
   if(lo>hi||!mask)return;
   ++visits;
   if(i==0)mask&=initial;
   else if(!(c&1))mask&=good[i&1][c%3];
   if(!mask)return;
   if(hi-lo+1<30){
      uint32_t present=0;
      for(U x=lo;x<=hi;x++)present|=1u<<(x%30);
      mask&=present; if(!mask)return;
   }
   if(hi-lo+1<=U(stop)){
     for(U x=lo;x<=hi;x++)if(mask&(1u<<(x%30))){
       ++checked;
       U y=U((U128(1)<<i)*x-U128(c)*D); assert(y>0&&y<D&&!bad(y));
       U run=i+1;
       for(;;){y*=2;if(y>=D)y-=D;if(bad(y))break;++run;assert(run<D);}
       if(run>peak || (run==peak && x<witness)){peak=run;witness=x;}
     }return;
   }
   U128 den=U128(1)<<(i+1);
   U split=U((U128(D)*(2*c+1)+den-1)/den);
   if(lo<split)go(lo,std::min(hi,split-1),2*c,i+1,mask);
   if(hi>=split)go(std::max(lo,split),hi,2*c+1,i+1,mask);
 }
 void run(int T){go(1,D-1,0,0,unit);assert(peak);std::cout<<T<<' '<<D<<' '<<peak+1<<' '<<witness<<' '<<visits<<' '<<checked<<std::endl;}
};
int main(int argc,char**argv){int start=argc>1?atoi(argv[1]):2,end=argc>2?atoi(argv[2]):13,stop=argc>3?atoi(argv[3]):32;U d=1;for(int T=1;T<=end;T++){d*=5;if(T>=start){Solver s(d,stop);s.run(T);}}}
