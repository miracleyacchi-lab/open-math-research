from check import *

def sample(B,Mh,Mg,full,n,seed):
    rng=np.random.default_rng(seed);K=2*B-Mg;D=Mh-B;f=sum(2*B-v-2 for v in full);a=min(D-f,K-2)
    Q=quotient(B,Mg,rng);fq=[quotient(B,v,rng) for v in full];Y=rng.integers(P,size=(B,Mh),dtype=np.int64);t=np.arange(1,Mh+1);W=kernel(Y);Qm=Y@(t[:,None]*W)%P;V=rng.integers(P,size=(Mh,2),dtype=np.int64);rows=[]
    for i in rng.choice(Mh,n,replace=False):
        J=norm_one(Y,t,W,Qm,fq,i)
        if J is None:return False
        rows.extend(partial(Y,t,W,J,Q,V,i))
    return rank(rows)>=min(K,a+2*n)
if __name__=='__main__':
    rng=np.random.default_rng(20261215);co=Counter();retry=0
    for B in (5,6,8,10,15,20,28):
        for m in range(B,2*B-2):
            for Mh,Mg in ((m,m+1),(m+1,m),(m+1,m+1)):
                D=Mh-B;K=2*B-Mg
                for w in (0,1,2,3):
                    full=tuple(m+(i%2) for i in range(w));f=sum(2*B-v-2 for v in full)
                    if f>D:continue
                    a=min(D-f,K-2)
                    for n in {1,max(1,(K-a+1)//2),max(1,(K-1)//2)}:
                        for j in range(8):
                            try:ok=sample(B,Mh,Mg,full,n,int(rng.integers(2**31)))
                            except AssertionError:ok=False
                            if ok:break
                            retry+=1
                        assert ok,(B,Mh,Mg,full,n);co['span checks']+=1;co['stronger than ordinary alone']+=int(a>0 and 2*n<K and a+2*n>=K)
    print(dict(co),'retries',retry,'PASS')
