#include <algorithm>
// Exact modular pivot search. Only row choices are exported as certificates.
// For a partial elimination the unsolved trailing block is the Schur complement.
#include <cstdint>
#include <utility>
#include <numeric>

static int inv(int a) {
    int z=1;
    for(int e=1007;e;e>>=1,a=a*a%1009) if(e&1) z=z*a%1009;
    return z;
}
extern "C" int reduce1009(int rows,int width,int pivots,int32_t* M,int32_t* order) {
    if (rows<pivots || width<pivots || pivots<0) return -1;
    std::iota(order, order+rows, 0);
    for(int j=0;j<pivots;++j) {
        int t=j;
        while(t<rows && !M[t*width+j]) ++t;
        if(t==rows) return j;
        if(t!=j) {
            std::swap(order[j],order[t]);
            std::swap_ranges(M+j*width,M+(j+1)*width,M+t*width);
        }
        int32_t* p=M+j*width;
        int mult=inv(p[j]);
        for(int k=j;k<width;++k) p[k]=p[k]*mult%1009;
        for(int i=j+1;i<rows;++i) {
            int32_t* a=M+i*width;
            int v=1009-a[j];
            if(v==1009) continue;
            for(int k=j;k<width;++k) a[k]=(a[k]+v*p[k])%1009;
        }
    }
    return pivots;
}
