import sys,math,itertools,random
import numpy as np
sys.path.insert(0,'/mnt/data/F049')
from verify_F049 import rank

def ranks(a,b,c,r,sets,p=1009):
    A,B,C=sets
    buckets=[[] for _ in range(r)]
    for i,j,k in itertools.product(range(a),range(b),range(c)):
        buckets[(A[i]+B[j]+C[k])%r].append((i,j,k))
    rr=[];dd=[]
    for es in buckets:
        mat=np.zeros((a+b+c,len(es)),np.int64)
        for n,(i,j,k) in enumerate(es):mat[[i,a+j,a+b+k],n]=1
        rr.append(rank(mat,p));dd.append(len(es))
    return sum(rr),max(dd),sum(v>u for v,u in zip(dd,rr)),rr,dd

def test(a,b,c,r,seed=123,attempts=50):
    rng=random.Random(seed);best=(-1,None);kind=None
    candidates=[('radix',[list(range(a)),[a*j%r for j in range(b)],[a*b*k%r for k in range(c)]])]
    units=[u for u in range(1,r) if math.gcd(u,r)==1]
    for _ in range(attempts//2):
        s,t=rng.choice(units),rng.choice(units)
        candidates.append(('strides',[list(range(a)),[s*j%r for j in range(b)],[t*k%r for k in range(c)]]))
    for _ in range(attempts//2):candidates.append(('random',[rng.sample(range(r),a),rng.sample(range(r),b),rng.sample(range(r),c)]))
    for name,s in candidates:
        if any(len(set(v))!=len(v) for v in s):continue
        rk,mx,bad,_,_=ranks(a,b,c,r,s)
        if rk>best[0]:best=(rk,s);kind=name
        if rk==a*b*c:break
    return best,kind
if __name__=='__main__':
    cases=[(3,3,3),(3,5,5),(4,4,4),(4,4,6),(4,5,6),(4,5,8),(5,5,5),(5,5,7),(5,6,8),(5,7,16),(6,6,6),(6,6,14),(6,7,8),(6,8,12),(7,8,9),(8,8,8),(8,9,10)]
    for a,b,c in cases:
        D=a+b+c-2;r=(a*b*c+D-1)//D
        best,kind=test(a,b,c,r,123+a*b*c,100)
        print((a,b,c,r),best[0],a*b*c,kind,best[1],flush=True)
