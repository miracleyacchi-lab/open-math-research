"""Actual coincident own-slope half-arm ranks, with all r radials shared."""
import numpy as np
from verify import arr,rank,normals

count=0
for t in range(3,9):
    for a,b in [(t+1,t+1),(t+2,t+3),(t+3,t+2)]:
        for dd in (max(1,a-3),a,a+3,2*a-3):
            d=dd+((t*(a+b-2)+dd)%2)
            r=a*b-(t*(a+b-2)+d)//2
            if r<t+2:continue
            key=f'coincident-half:{t}:{a}:{b}:{d}'
            y=arr(key+':y',(r,a));z=arr(key+':z',(r,b));X=np.c_[np.ones(t,np.int64),np.arange(1,t+1,dtype=np.int64)]
            for p in (1009,1013):
                K=normals(y,z,t,d,1,p)[0]
                M=[np.einsum('i,diab,b->ad',x,K,z[-1])%p for x in X]
                for Q in M:
                    assert rank(Q,p)==min(d,a-2),(t,a,b,d,p,'one')
                    count+=1
                if t%2==0 and ((b>=t+2 and a>=t+2) or (b==t+1 and d<=2*a-t-4)):
                    N=[np.einsum('i,diab,b->ad',x,K,z[-2])%p for x in X]
                    for Q in M:
                        for R in N:
                            assert rank(np.concatenate([Q,R],axis=0),p)==min(d,2*(a-2)),(t,a,b,d,p,'two')
                            count+=1
print('coincident-half-arm checks',count)
