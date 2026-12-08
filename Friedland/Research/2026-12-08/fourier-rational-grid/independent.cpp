#include <iostream>
#include <vector>
#include <cstdint>
using namespace std;
constexpr int P=1009;
int modpow(int a,int b){int r=1;while(b){if(b&1)r=r*a%P;a=a*a%P;b>>=1;}return r;}
int main(){int nr,nc;while(cin.read((char*)&nr,4)&&cin.read((char*)&nc,4)){
 vector<uint16_t> A((size_t)nr*nc);cin.read((char*)A.data(),A.size()*2); if(!cin)return 2;
 int r=0;for(int j=0;j<nc && r<nr;j++){int k=r;while(k<nr && !A[(size_t)k*nc+j])k++;if(k==nr)continue;
 auto *x=&A[(size_t)r*nc];auto *y=&A[(size_t)k*nc]; if(k!=r)for(int t=j;t<nc;t++)swap(x[t],y[t]);
 int inv=modpow(x[j],P-2);for(int t=j;t<nc;t++)x[t]=x[t]*inv%P;
 for(int i=r+1;i<nr;i++){auto *z=&A[(size_t)i*nc];int f=z[j];if(!f)continue;z[j]=0;for(int t=j+1;t<nc;t++)z[t]=(z[t]+P*P-f*x[t])%P;}r++;}
 cout<<r<<endl;
} }
