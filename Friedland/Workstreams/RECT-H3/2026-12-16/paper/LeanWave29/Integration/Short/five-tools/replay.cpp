// Exact replay of the projected free-arm ranks. No search, no floating point.
// Anchor crosses use basis elements in the corresponding fixed label.
#define main mixed_main
#include "mixed_radix.cpp"
#undef main
#include "fixed_groups.hpp"
#include <fstream>
#include <string>
int main(int argc,char** argv){
 if(argc!=3)return 2;
 auto l=read_layout();auto& [a,b,c,n,S,F,gg]=l;
 if(n*S+F!=(a*b*c+a+b+c-3)/(a+b+c-2))throw runtime_error("not critical");
 const int d=a+b+c;
 std::ifstream logs(argv[1]);bool nonzero=std::stoi(argv[2]);
 long long tot=0;int mx=0;
 for(int h=0;h<n;h++){
  int hh=0,num=0;string rank;
  if(!(logs>>hh>>rank>>state>>num)||hh!=h||num<1)throw runtime_error("bad seed line");
  auto draw=[&](){return nonzero ? 1+rand64()%4 : rand64()%5;};
  auto& g=gg[h];const int m=g.size();
  string expected=to_string(m)+"/"+to_string(m);
  if(rank!=expected)throw runtime_error("rank count mismatch");
  vector<vector<int>> mat(S*d,vector<int>(m));
  vector<int> x(a),y(b),z(c);
  for(int t=0;t<S;t++){
   for(int& u:x)u=draw();for(int& u:y)u=draw();for(int& u:z)u=draw();
   for(int w=0;w<m;w++){
    auto [i,j,k]=g[w];int r=t*d;
    mat[r+i][w]=y[j]*z[k]%5;mat[r+a+j][w]=x[i]*z[k]%5;mat[r+a+b+k][w]=x[i]*y[j]%5;
   }
  }
  int v=rank_matrix<5>(mat);
  if(v!=m)throw runtime_error("rank defect");
  tot+=m;mx=max(mx,m);
 }
 if(tot+(long long)F*(d-2)!=a*b*c)throw runtime_error("missing rows");
 cout<<"C GF(5) "<<a<<" "<<b<<" "<<c<<" r="<<n*S+F<<" K="<<n<<" s="<<S<<" f="<<F
     <<" full="<<n<<" max_free_rows="<<mx<<" free_rows="<<tot<<" anchor_rows="<<F*(d-2)<<" total="<<a*b*c<<"\n";
}
