#include <cstdio>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <cstdlib>
constexpr int P=101;
int inv(int a){for(int b=1;b<P;++b) if(a*b%P==1)return b;return 0;}
int main(int argc,char**argv){if(argc<4)return 1;int m=atoi(argv[1]),n=atoi(argv[2]);FILE* f=fopen(argv[3],"rb");if(!f)return 2;std::vector<uint16_t> A((size_t)m*n);if(fread(A.data(),sizeof(uint16_t),A.size(),f)!=A.size())return 3;fclose(f);int r=0;
for(int j=0;j<n&&r<m;j++){
 int k=r;while(k<m&&!A[(size_t)k*n+j])++k;if(k==m)continue;
 auto *p=A.data()+(size_t)r*n,*q=A.data()+(size_t)k*n;
 if(k!=r)for(int l=j;l<n;++l)std::swap(p[l],q[l]);
 uint32_t v=inv(p[j]);for(int l=j;l<n;++l)p[l]=(uint32_t)p[l]*v%P;
 for(int i=r+1;i<m;++i){auto *z=A.data()+(size_t)i*n;uint32_t c=z[j];if(!c)continue;uint32_t d=P-c;
 #pragma GCC ivdep
 for(int l=j;l<n;++l)z[l]=((uint32_t)z[l]+d*p[l])%P;
 }
 ++r;
}
printf("%d\n",r);
}
