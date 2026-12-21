#include <bits/stdc++.h>

namespace v20 {
#include "v20/src20/central.library.cpp"
}
namespace v21 {
#include "v21/src21/central.library.cpp"
}

int main() {
  for(int a=25;a<27;a++) {
    v20::a=a; v21::a=a;
    for(int b=100;b<30*a;b++) {
      for(int t=5;t<=a+b-8;t+=7) {
        const int before=v20::interval(v20::Box{b,b,t,t});
        const int after=v21::interval(v21::Box{b,b,t,t});
        if(before==0&&after==5) {
          std::cout << "a=" << a << " b=" << b << " t=" << t
                    << " V20_rectangle_gate=" << before << " V21_rectangle_gate=" << after
                    << " E=" << v21::E0(b,t) << " R=" << v21::R0(b,t) << "\n";
          return 0;
        }
      }
    }
  }
  return 1;
}
