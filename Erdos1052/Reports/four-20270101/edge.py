from joint import *
prime=lru_cache(None)(prime)
def cert(block,cut,L):
    @lru_cache(None)
    def up(p):
        if p in block:return F(0)
        if p>10000:return F(1,p-1)
        K=min(2*p,512)
        best=max(F(2,K*p-2)-L,F(2,max(cut,K*p-2)))
        for k in range(2,K,2):
            r=k*p-1
            if odd(k)==1 and prime(r):best=max(best,loghi(r)+up(r)-(L if r<=cut else 0))
        return best
    U=F(6,2**18)+F(6,3**13)+F(1,2**97)+F(1,3**97)
    for i in range(1,19):
        for j in range(13):
            p=2**i*3**j-1
            if prime(p):U+=loghi(p)+up(p)
    return U
for block,params in [((5,7),[(128,15,2),(1024,5,4),(100000,4,7)]),((5,),[(128,70,1)]),((7,),[(1024,25,2)])]:
    for cut,m,count in params:
        L=F(m,1000)
        W=cert(block,cut,L)+(count-1)*L
        assert W<loglo(1)
        print(block,cut,m,count,int(W*10**6)+1)
