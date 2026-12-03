// Exact modular row rank of a uint16 little-endian matrix from stdin.
#include <cstdio>
#include <vector>
#include <cstdint>
#include <cstdlib>
#include <algorithm>
template<int P> int rank_matrix(int m,int n){
    std::vector<uint16_t> raw((size_t)m*n);
    if(fread(raw.data(),sizeof(uint16_t),raw.size(),stdin)!=raw.size())return -1;
    std::vector<int> a(raw.begin(),raw.end());std::vector<int> inv(P);
    for(int i=1;i<P;i++)for(int j=1;j<P;j++)if(i*j%P==1){inv[i]=j;break;}
    int k=0;
    for(int j=0;j<n && k<m;j++){
        int t=k;while(t<m && a[(size_t)t*n+j]==0)t++;
        if(t==m)continue;
        int *u=&a[(size_t)k*n],*v=&a[(size_t)t*n];
        if(t!=k)std::swap_ranges(u,u+n,v);
        int s=inv[u[j]];for(int l=j;l<n;l++)u[l]=u[l]*s%P;
        for(int i=k+1;i<m;i++){
            int *w=&a[(size_t)i*n];int f=w[j];if(!f)continue;w[j]=0;
            const int F=P-f;
            for(int l=j+1;l<n;l++)w[l]=(w[l]+F*u[l])%P;
        }
        k++;
    }
    return k;
}
int main(int argc,char** argv){if(argc!=4)return 2;int p=atoi(argv[1]),m=atoi(argv[2]),n=atoi(argv[3]);int r=-1;if(p==109)r=rank_matrix<109>(m,n);else if(p==163)r=rank_matrix<163>(m,n);if(r<0)return 3;printf("%d\n",r);}
