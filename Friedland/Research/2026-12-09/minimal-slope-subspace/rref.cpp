#include <cstdint>
#include <algorithm>
// All entries in [0,P-1], exact uint32 arithmetic, P<=1013.
template <uint32_t P> uint32_t powmod(uint32_t a, uint32_t e) {
    uint32_t b=1;
    while(e){if(e&1)b=b*a%P; a=a*a%P;e>>=1;}
    return b;
}
template <uint32_t P> int reduce(uint32_t *M,int nr,int nc,int *piv,int full){
    int j=0;
    for(int i=0;i<nc && j<nr;++i){
        int k=j;while(k<nr && M[(int64_t)k*nc+i]==0)++k;
        if(k==nr)continue;
        uint32_t *v=M+(int64_t)j*nc,*w=M+(int64_t)k*nc;
        if(k!=j)std::swap_ranges(v,v+nc,w);
        uint32_t d=powmod<P>(v[i],P-2);
        for(int l=i;l<nc;++l)v[l]=v[l]*d%P;
        for(k=full?0:j+1;k<nr;++k){
            if(k==j)continue;
            w=M+(int64_t)k*nc;
            uint32_t c=w[i];if(!c)continue;
            for(int l=i;l<nc;++l)w[l]=(w[l]+P*P-c*v[l])%P;
        }
        piv[j++]=i;
    }
    return j;
}
extern "C" int rr(uint32_t *M,int nr,int nc,int *piv,int full,int prime){
    if(prime==1009)return reduce<1009>(M,nr,nc,piv,full);
    if(prime==1013)return reduce<1013>(M,nr,nc,piv,full);
    return -1;
}
