#include <cstdint>
#include <iostream>
#include <algorithm>
using Z=int64_t;
int main(){
  Z good=0, bad=0, tested=0, biggest_gap=0, max_failed_a=0;
  for(Z a=14;a<20000;a++) {
    // For a>=81, delta>=33 is covered by the explicit concavity proof.
    for(Z delta=1;delta<=std::min(a-3,a>=81?Z(32):a-3);delta++){
      Z D=2*a-delta-4,P=a*D*delta;
      for(Z ep=0;ep<2;ep++){
        Z b0=a+ep,b=b0, J=4-((a*(2*b0-delta))%4);
        bool ok=false;
        for(;b<=3*a;b+=2){
          Z S=2*b+D;
          Z k=(P+(4-J)*S-1)/(4*S), ex=(4*k+J)*S-P;
          tested++;
          if(0<=ex && ex<4*S && ex<=4*k){
            ok=true; good++; biggest_gap=std::max(biggest_gap,b-b0); break;
          }
        }
        if(!ok){
          if(bad<480) std::cout<<"MISS "<<a<<" "<<delta<<" "<<ep<<" "<<J<<"\n";
          bad++; max_failed_a=std::max(max_failed_a,a);
        }
      }
    }
  }
  std::cout<<"good="<<good<<" bad="<<bad<<" tested="<<tested<<" max_width_increment="<<biggest_gap<<" max_failed_a="<<max_failed_a<<"\n";
  return max_failed_a>286;
}
