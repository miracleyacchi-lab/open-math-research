#include <algorithm>
#include <cstdint>
template<int P> int power(int a,int e){int v=1;for(;e;e>>=1,a=a*a%P)if(e&1)v=v*a%P;return v;}
template<int P> int rank(int32_t* A,int n,int m){int r=0;for(int j=0;j<m&&r<n;j++){int k=r;while(k<n&&!A[(size_t)k*m+j])++k;if(k==n)continue;auto *u=A+(size_t)r*m,*v=A+(size_t)k*m;for(int l=j;l<m;l++)std::swap(u[l],v[l]);int iv=power<P>(u[j],P-2);for(int l=j;l<m;l++)u[l]=u[l]*iv%P;for(int i=r+1;i<n;i++){v=A+(size_t)i*m;int z=v[j];if(z){v[j]=0;for(int l=j+1;l<m;l++)v[l]=(P*P+v[l]-z*u[l])%P;}}r++;}return r;}
extern "C" int gf_rank(int32_t* A,int n,int m,int p){if(p==1009)return rank<1009>(A,n,m);if(p==1013)return rank<1013>(A,n,m);return -1;}
