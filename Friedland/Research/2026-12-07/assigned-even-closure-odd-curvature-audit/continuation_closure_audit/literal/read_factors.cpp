#define main pinned_search_main
#include "literal.cpp"
#undef main
#include <fstream>
int main(int argc,char**argv){
 if(argc!=2)return 3;
 std::ifstream in(argv[1]);int a,m,r,p;
 if(!(in>>a>>m>>r>>p)||a<1||m<1||r<1||(p!=2&&p!=3))return 4;
 int n=a*m*m;if(n>10000)return 5;
 std::vector<std::vector<int>> f(r,std::vector<int>(a+2*m));
 for(auto& row:f)for(auto&v:row)if(!(in>>v)||v<0||v>=p)return 6;
 int extra;if(in>>extra)return 7;
 Basis basis(n,p);auto ix=[m](int i,int j,int k){return (i*m+j)*m+k;};
 for(auto&v:f){const int*x=v.data(),*y=x+a,*z=y+m;
  for(int i=0;i<a;++i){basis.clear();for(int j=0;j<m;++j)for(int k=0;k<m;++k)basis.set(ix(i,j,k),y[j]*z[k]%p);basis.insert();}
  for(int j=0;j<m;++j){basis.clear();for(int i=0;i<a;++i)for(int k=0;k<m;++k)basis.set(ix(i,j,k),x[i]*z[k]%p);basis.insert();}
  for(int k=0;k<m;++k){basis.clear();for(int i=0;i<a;++i)for(int j=0;j<m;++j)basis.set(ix(i,j,k),x[i]*y[j]%p);basis.insert();}
 }
 std::cout<<"LITERAL_FILE a="<<a<<" m="<<m<<" r="<<r<<" p="<<p<<" rows="<<n<<" columns="<<r*(a+2*m)<<" rank="<<basis.rank<<"\n";
 return basis.rank==n?0:2;
}
