#include "central.library.cpp"
int main() {
  a=25; b=47; t=5; L=a+b-2; c=L+t;
  assert(size(Box{47,47,5,5}) == 1);
  const int v19=interval({47,47,5,5}), v18=check();
  std::cout << "a=" << a << " b=" << b << " t=" << t << " central_singleton=" << v19
            << " original_check=" << v18 << "\n";
  return 0;
}
