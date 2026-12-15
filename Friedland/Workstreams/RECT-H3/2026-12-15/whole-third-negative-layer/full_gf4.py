"""Exact genuine pair/Gale certificate over GF(4); no dimension extrapolation."""
from random import Random
import hashlib,json,sys,itertools

def scalar(v,s):
    a,b=v
    if s==0:return 0,0
    if s==1:return a,b
    if s==2:return b,a^b
    return a^b,a

def val(v,i):return ((v[0]>>i)&1)+2*((v[1]>>i)&1)
def code(xs):
    xs=tuple(xs)
    return sum((x&1)<<i for i,x in enumerate(xs)),sum((x>>1)<<i for i,x in enumerate(xs))
def tensor(a,b,n):
    z=w=0
    for i,t in enumerate(a):
        x,y=scalar(b,t);z|=x<<(i*n);w|=y<<(i*n)
    return z,w

def put(v,P):
    a,b=v
    while a or b:
        i=(a|b).bit_length()-1
        s=((a>>i)&1)+2*((b>>i)&1)
        cur=P[i]
        if cur is None:
            if s==2: a,b=a^b,a
            elif s==3:a,b=b,a^b
            P[i]=(a,b)
            return True
        x,y=cur
        if s==1:a,b=a^x,b^y
        elif s==2:a,b=a^y,b^x^y
        else:a,b=a^x^y,b^x
    return False

def dot(v,w):
    a,b=v;c,d=w
    s=(((a&c)^(b&d)).bit_count()&1)
    t=(((a&d)^(b&c)^(b&d)).bit_count()&1)
    return s+2*t

def null(P):
    out=[]
    for j,col in enumerate(P):
        if col is not None:continue
        x=1<<j;y=0
        for i in range(j+1,len(P)):
            p=P[i]
            if p is None:continue
            s=dot(p,(x,y))
            if s&1:x|=1<<i
            if s&2:y|=1<<i
        assert not any(dot(p,(x,y)) for p in P if p is not None)
        out.append((x,y))
    return out

def verify(a,b,c,seed):
    L=a+b-2;r=(a*b*c+L+c-1)//(L+c);E=a*b-r;d=E-L;h=r-c
    assert E==2*L+3
    rng=Random(seed)
    def factor(n):
        return tuple(rng.randrange(4) for _ in range(n))
    xs=rng.sample([(0,)*j+(1,)+w for j in range(a) for w in itertools.product(range(4),repeat=a-j-1)],r) if a<=7 else [factor(a) for _ in range(r)];ys=[factor(b) for _ in range(r)]
    if any(not any(z) for z in xs+ys): return None
    first=[None]*(a*b)
    for x,y in zip(xs,ys):put(tensor(x,code(y),b),first)
    W=null(first)
    if len(W)!=E:return None
    gamma=[factor(h) for _ in range(r)]
    check=[None]*h
    for g in gamma:put(code(g),check)
    if any(q is None for q in check):return None
    piv=[None]*(h*E);actual=0
    for idx,(x,y) in enumerate(zip(xs,ys)):
        yy=code(y);P=[None]*E
        for i in range(a):
            q=yy[0]<<(i*b),yy[1]<<(i*b)
            put(code(dot(w,q) for w in W),P)
        for j in range(b):
            q=tensor(x,(1<<j,0),b)
            put(code(dot(w,q) for w in W),P)
        K=null(P)
        if len(K)!=d:return None
        for k in K:
            if not put(tensor(gamma[idx],k,E),piv):
                return None
            actual+=1
    assert actual==r*d
    return dict(a=a,b=b,c=c,seed=seed,radial_rank=r,pair_normal_dim=d,
      gale_rows=h,normal_array_rank=actual,normal_cols=r*d,normal_rows=h*E,
      sigma=r*L-c*E,spec_sha256=hashlib.sha256(repr((xs,ys,gamma)).encode()).hexdigest())
CASES=[(5, 18, 21), (5, 45, 61), (5, 51, 70), (5, 53, 73), (5, 57, 79), (5, 59, 82), (5, 61, 85), (5, 63, 88), (6, 8, 9), (6, 9, 11), (6, 10, 13), (6, 11, 15), (6, 13, 18), (6, 14, 20), (6, 15, 22), (6, 16, 24), (6, 17, 26), (6, 37, 66), (6, 40, 72), (6, 42, 76), (6, 43, 78), (7, 8, 12), (7, 18, 36), (7, 20, 41), (8, 14, 32), (9, 9, 21), (9, 12, 31)]
ids=range(len(CASES)) if len(sys.argv)<2 else map(int,sys.argv[1:])
for idx in ids:
    a,b,c=CASES[idx]
    for seed in [[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][idx]]:
        z=verify(a,b,c,seed)
        if z:
            print(json.dumps(z),flush=True)
            break
    else:raise AssertionError((a,b,c,"no witness"))
