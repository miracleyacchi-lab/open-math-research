// Exact literal tangent rank over GF(2) or GF(3). No floating point.
// Deterministic splitmix64 generator, factors in {0,...,p-1}.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
#include <stdexcept>
#include <array>
using U=uint64_t;
U rng(U& x){U z=(x+=0x9e3779b97f4a7c15ULL); z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL; z=(z^(z>>27))*0x94d049bb133111ebULL;return z^(z>>31);}
struct Basis{
 int n,w,p,rank=0; std::vector<U> b1,b2,c1,c2; std::vector<char> used;
 Basis(int N,int P):n(N),w((N+63)/64),p(P),b1((size_t)N*w),b2(P==3?(size_t)N*w:0),c1(w),c2(w),used(N){}
 void clear(){std::fill(c1.begin(),c1.end(),0);std::fill(c2.begin(),c2.end(),0);}
 void set(int i,int v){if(v==1)c1[i/64]|=U(1)<<(i%64);if(v==2)c2[i/64]|=U(1)<<(i%64);}
 void insert(){for(int j=0;j<w;++j){while(c1[j]|c2[j]){int z=__builtin_ctzll(c1[j]|c2[j]);int i=64*j+z;if(i>=n)throw std::runtime_error("padding");size_t off=(size_t)i*w;bool one=(c1[j]>>z)&1;
 if(!used[i]){used[i]=1;++rank;if(p==3&&!one)std::swap(c1,c2);std::copy(c1.begin()+j,c1.end(),b1.begin()+off+j);if(p==3)std::copy(c2.begin()+j,c2.end(),b2.begin()+off+j);return;}
 if(p==2){for(int t=j;t<w;++t)c1[t]^=b1[off+t];}
 else{for(int t=j;t<w;++t){U a=c1[t],b=c2[t],c=b1[off+t],d=b2[off+t];if(one)std::swap(c,d); // add -coefficient times normalized basis
 U az=~(a|b),cz=~(c|d);c1[t]=(a&cz)|(az&c)|(b&d);c2[t]=(b&cz)|(az&d)|(a&c);}}
 }}}
};
int verify(int a,int m,int p,U seed){int n=a*m*m,r=(n+a+2*m-3)/(a+2*m-2);Basis b(n,p);std::vector<int>x(a),y(m),z(m);U state=seed;auto idx=[m](int i,int j,int k){return (i*m+j)*m+k;};
 for(int l=0;l<r;++l){for(int&v:x)v=rng(state)%p;for(int&v:y)v=rng(state)%p;for(int&v:z)v=rng(state)%p;
 for(int i=0;i<a;++i){b.clear();for(int j=0;j<m;++j)for(int k=0;k<m;++k)b.set(idx(i,j,k),y[j]*z[k]%p);b.insert();}
 for(int j=0;j<m;++j){b.clear();for(int i=0;i<a;++i)for(int k=0;k<m;++k)b.set(idx(i,j,k),x[i]*z[k]%p);b.insert();}
 for(int k=0;k<m;++k){b.clear();for(int i=0;i<a;++i)for(int j=0;j<m;++j)b.set(idx(i,j,k),x[i]*y[j]%p);b.insert();}
 if(b.rank==n)return n;
 }return b.rank;}
int main(){int a,m;while(std::cin>>a>>m){int n=a*m*m;bool ok=false;for(int p:{2,3}){for(U seed=20261207;seed<20261207+12;++seed){int v=verify(a,m,p,seed);std::cout<<a<<" "<<m<<" "<<p<<" "<<seed<<" "<<v<<"/"<<n<<std::endl;if(v==n){ok=true;break;}}if(ok)break;}if(!ok)return 1;}return 0;}
