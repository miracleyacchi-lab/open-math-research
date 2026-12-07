"""Literal full tangent rows, independent RNG and descending-pivot elimination.
No jet/dependency elimination or tile quotient used here."""
import numpy as np

def test(d,b,c,t,pts,E,p,rng):
    n=d*b*c;R={};bases=[np.eye(x,dtype=np.int64) for x in (d,b,c)]
    def product(x,y,z):return np.multiply.outer(np.multiply.outer(x,y),z).ravel()
    def add(row):
        row=row%p
        while np.any(row):
            j=int(np.flatnonzero(row)[-1]);w=R.get(j)
            if w is None:R[j]=row*pow(int(row[j]),-1,p)%p;return
            row=(row-int(row[j])*w)%p
    for x,y,z in pts:
        for xx in bases[0]:add(product(xx,y,z))
        for yy in bases[1]:add(product(x,yy,z))
        for zz in bases[2]:add(product(x,y,zz))
    D=n-t*(d+b+c-2)
    assert len(R)==n-D,(d,b,c,t,'base',len(R),n-D)
    for e in range(1,E+1):
        y,z=rng.integers(1,p,b),rng.integers(1,p,c)
        for x in bases[0]:add(product(x,y,z))
        assert len(R)==min(n,n-D+d*e),(d,b,c,t,e,len(R),min(n,n-D+d*e))
    return len(R)

def factors(d,b,c,t,p,rng,mode):
    Y,Z=np.eye(b,dtype=np.int64),np.eye(c,dtype=np.int64)
    vec=lambda n:rng.integers(1,p,n)
    if mode=='under':return [(vec(d),vec(b),vec(c)) for _ in range(t)]
    if d==4:
        v=2*b-t;v0=4+(v-4)%4;pad=(b-v)%2;h=v0+pad;t0=v0+2*pad
        q=(b-v-pad)//2;ordinary=v-v0
    else:
        q=(t-b)//(d-2);v=b-2*q;h=v;t0=v;ordinary=0;pad=0
    pts=[]
    if pad:
        for _ in range(t0):pts.append((vec(d),vec(h)@Y[:h],vec(h)@Z[:h]))
    else:
        for i in range(h):pts.append((vec(d),Y[i],Z[i]))
    for i in range(h,h+ordinary):pts.append((vec(d),Y[i],Z[i]))
    for j in range(q):
        i=h+ordinary+2*j
        for _ in range(d):pts.append((vec(d),vec(2)@Y[i:i+2]+vec(h)@Y[:h],vec(2)@Z[i:i+2]+vec(h)@Z[:h]))
    assert len(pts)==t
    return pts

def main():
    # The four-slice cases use all prefixes; arbitrary d checks E=0 only.
    cases=[(4,5,5,5,'under'),(4,8,11,4,'under'),(4,9,11,13,'over'),(4,12,13,20,'over'),(4,11,16,16,'over'),(4,14,15,20,'over'),(4,13,13,20,'over')]
    for d in (5,6,7,8,9,10):
        h=d//2 if d%2==0 else (d+3)//2
        for q in (1,2):
            b=h+2*q;cases.append((d,b,b+1,h+d*q,'over'))
    n=retry_count=0
    for p in (1009,1013):
        for i,(d,b,c,t,mode) in enumerate(cases):
            for retry in range(5):
                seed=19831+100*i+retry;rng=np.random.default_rng(seed)
                E=(d*b*c-t*(d+b+c-2)+d-1)//d if d==4 else 0
                try:rank=test(d,b,c,t,factors(d,b,c,t,p,rng,mode),E,p,rng)
                except AssertionError as err:print('RETRY',p,seed,err,flush=True);retry_count+=1;continue
                print('PASS',p,seed,d,b,c,t,E,rank,flush=True);n+=1;break
            else:raise RuntimeError((d,b,c,t,p))
    print('SUCCESS',n,'of',2*len(cases),'retries',retry_count)
if __name__=='__main__':main()
