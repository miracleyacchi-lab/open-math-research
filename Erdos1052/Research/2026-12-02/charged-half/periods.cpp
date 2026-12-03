#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
// Exact forward doubling and independent inverse-doubling cycle scan.
int main(int argc, char** argv) {
  unsigned W=argc>1?std::stoul(argv[1]):12;
  assert(W>=2 && W<=12);
  bool reverse=argc>2 && std::string(argv[2])=="reverse";
  std::uint64_t D=5;
  for(unsigned T=2;T<=W;++T) {
    D*=5; const std::uint64_t P=4*(D/5);
    std::uint64_t x=1, first=P, last=0, count=0, gap=0;
    for(std::uint64_t i=0;i<P;++i) {
      // Odd residual R=D-x iff x even. Legendre symbol of x mod 5
      // is +1 for 1,4 and -1 for 2,3. Require x == symbol mod 3.
      unsigned mod5=x%5;
      bool good=(mod5==1 || mod5==4)? x%3==1 : x%3==2;
      if(!(x&1) && !good) {
        if(first==P) first=i; else gap=std::max(gap,i-last);
        last=i; ++count;
      }
      if(reverse) x=(x+(x&1)*D)/2;
      else { x*=2; if(x>=D) x-=D; }
      assert(x!=1 || i+1==P);
    }
    assert(x==1 && count>0);
    gap=std::max(gap,first+P-last);
    std::cout<<T<<' '<<D<<' '<<P<<' '<<count<<' '<<gap<<'\n';
  }
}
