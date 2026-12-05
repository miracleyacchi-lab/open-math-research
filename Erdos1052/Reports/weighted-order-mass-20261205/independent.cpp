// Independent exact row certificate verification. Build: g++ -O3 -std=c++17 independent.cpp -o independent
// Run in the directory containing vector.i64 from certify.py.
#include <boost/multiprecision/cpp_int.hpp>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <vector>
using boost::multiprecision::cpp_int;
using U = unsigned long long;
using I = __int128_t;
const U D=10000000000ULL;
const int Q=1616615, HMAX=127;
cpp_int powi(cpp_int a,int n){cpp_int r=1;while(n){if(n&1)r*=a;n>>=1;if(n)a*=a;}return r;}
U ceilratio(cpp_int n,cpp_int d){assert(n>=0&&d>0);cpp_int v=(n+d-1)/d;assert(v<=std::numeric_limits<U>::max());return v.convert_to<U>();}
bool allowed(int z){if(z%5==0)return false;for(int p:{7,11,13,17,19}){if(z%p==0||z%p==p-1)return false;}return true;}
int main(){
 assert(5*7*11*13*17*19==Q);
 assert(powi(8351,50)*powi(2,13)>powi(10000,50));
 std::vector<int> id(Q,-1), states;
 for(int z=0;z<Q;z++)if(allowed(z)){id[z]=(int)states.size();states.push_back(z);}
 assert(states.size()==504900);
 std::ifstream f("vector.i64",std::ios::binary);assert(f);
 std::vector<U> u(states.size());
 for(U &v:u){v=0;for(int j=0;j<8;j++){int ch=f.get();assert(ch!=EOF);v|=(U)ch<<(8*j);}assert(v>0&&v<(1ULL<<40));}
 assert(f.get()==EOF);U lo=*std::min_element(u.begin(),u.end()), hi=*std::max_element(u.begin(),u.end());
 std::vector<std::pair<int,U>> edges;
 int mod=1;
 for(int h=1;h<=HMAX;h++){
  mod=2*mod%Q;
  if(h%2==1)edges.push_back({mod,ceilratio(cpp_int(D)*powi(8351,h),powi(10000,h))});
 }
 // x^(129)/(1-x^2), and x/(1-x)*lambda/(1-lambda).
 U tail=ceilratio(cpp_int(D)*powi(8351,HMAX+2)*powi(10000,2),powi(10000,HMAX+2)*(powi(10000,2)-powi(8351,2)));
 U mixed=ceilratio(cpp_int(D)*8351,cpp_int(10000-8351)*(100000000-1));
 U count=0,maxrowsum=0;I minslack=-1;
 // Independently evaluate every row directly, with exact 128-bit accumulators;
 // no sparse matrix or floating-point iteration.
 for(size_t i=0;i<states.size();i++){
   int z=states[i];I sum=0;U rs=0;
   for(auto [mult,w]:edges){int dest=(int)(((long long)mult*z+Q-1)%Q);int j=id[dest];if(j<0)continue;sum+=(I)w*u[j];rs+=w;count++;}
   maxrowsum=std::max(maxrowsum,rs);
   I pure=sum+(I)tail*hi;
   assert(100*pure<=99*(I)D*u[i]);
   I slack=199*(I)D*u[i]-200*(pure+(I)mixed*hi);assert(slack>=0);if(minslack<0||slack<minslack)minslack=slack;
 }
 assert(minslack<=std::numeric_limits<U>::max());
 std::cout<<"{\n  \"states\": "<<states.size()<<",\n  \"edges\": "<<count<<",\n  \"min_vector\": "<<lo<<",\n  \"max_vector\": "<<hi<<",\n  \"max_row_sum\": "<<maxrowsum<<",\n  \"pure_tail_weight\": "<<tail<<",\n  \"mixed_weight\": "<<mixed<<",\n  \"min_full_slack\": "<<(U)minslack<<",\n  \"all_rows_verified\": true\n}\n";
}
