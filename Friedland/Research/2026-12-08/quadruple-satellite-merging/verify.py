"""Exact four-slice jet tests. All ranks over prime fields; no numerical threshold."""
import random, itertools, sys
import numpy as np

def put(B,v,p):
    v=np.asarray(v,dtype=np.int64).copy()%p
    while np.any(v):
        i=int(np.flatnonzero(v)[0]);w=B.get(i)
        if w is None:B[i]=v*pow(int(v[i]),-1,p)%p;return
        v=(v-int(v[i])*w)%p

def context(b,c,p,seed):
    rng=random.Random(seed)
    def vec(d):return np.array([rng.randrange(p) for _ in range(d)],dtype=np.int64)
    def prod(x,y,z):return np.einsum('i,j,k->ijk',x,y,z).ravel()%p
    return vec,prod,np.eye(4,dtype=np.int64),np.eye(b,dtype=np.int64),np.eye(c,dtype=np.int64)

def prefixes(B,N,D,p,vec,prod,A,b,c):
    if len(B)!=N-D:return ('base',len(B),N-D)
    for e in range(1,(D+3)//4+1):
        y,z=vec(b),vec(c)
        for x in A:put(B,prod(x,y,z),p)
        if len(B)!=min(N,N-D+4*e):return ('prefix',e,len(B),min(N,N-D+4*e))
    return None

def jet(v0,pad,j,e,mode,p,seed):
    h=v0+pad;t0=v0+2*pad;core=4*h*h-t0*(2*h+2)
    b=h+2*j;c=b+e;N=4*b*c;B={};pts=[]
    vec,prod,A,Y,Z=context(b,c,p,seed)
    if pad==0:
        for i in range(h):pts.append((vec(4),Y[i],Z[i],None,None,-1))
    else:
        for _ in range(t0):pts.append((vec(4),vec(h)@Y[:h],vec(h)@Z[:h],None,None,-1))
    for s in range(j):
        I=list(range(h+2*s,h+2*s+2))
        for _ in range(4):pts.append((vec(4),vec(2)@Y[I],vec(2)@Z[I],vec(h)@Y[:h],vec(h)@Z[:h],s))
    for x,y,z,dy,dz,s in pts:
        for a in A:put(B,prod(a,y,z),p)
        for w in Y:put(B,prod(x,w,z),p)
        for w in Z:put(B,prod(x,y,w),p)
    D0=core+4*v0*j+e*(4*h-t0+4*j)
    if len(B)!=N-D0:return ('base',len(B),N-D0)
    for s in range(j):
        I=list(range(h+2*s,h+2*s+2));C={};old=len(B)
        for x,y,z,dy,dz,ss in pts:
            if ss!=s:continue
            rows=[(prod(a,y,z),prod(a,dy,z)+prod(a,y,dz)) for a in A]
            rows += [(prod(x,w,z),prod(x,w,dz)) for w in Y[I]]
            rows += [(prod(x,y,w),prod(x,dy,w)) for w in Z[I]]
            for row,drow in rows:
                row=row.copy()%p;drow=drow.copy()%p
                while np.any(row):
                    i=int(np.flatnonzero(row)[0]);q=C.get(i)
                    if q is None:
                        inv=pow(int(row[i]),-1,p);C[i]=(row*inv%p,drow*inv%p);break
                    a=int(row[i]);row=(row-a*q[0])%p;drow=(drow-a*q[1])%p
                else:put(B,drow,p)
        if len(C)!=16 or len(B)!=old+8:return ('jet',s,len(C),len(B)-old)
    D=D0-8*j
    if mode=='cross':
        for a in A:
            for y in Y[:h]:
                for z in Z[:h]:put(B,prod(a,y,z),p)
        D-=core
    return prefixes(B,N,D,p,vec,prod,A,b,c)

if __name__=='__main__':
    for v,pad in itertools.product(range(4,8),range(2)):
        for j,e,mode in [(1,0,'cross'),(0,0,'joint'),(0,1,'joint')]:
            res=jet(v,pad,j,e,mode,1009,12345)
            print(v,pad,j,e,mode,res,flush=True)

def cross(row,col,p,seed):
    # ('S',h) singleton, ('P',1) 2x2 four marks, ('G',h) h+1 general, ('U',h) no marks
    def width(ty):return 2 if ty[0]=='P' else ty[1]
    def count(ty):return {'S':ty[1],'P':4,'G':ty[1]+1,'U':0}[ty[0]]
    b,c=width(row),width(col);N=4*b*c;B={}
    vec,prod,A,Y,Z=context(b,c,p,seed)
    def marks(ty,I):
        if ty[0]=='S':return [(vec(4),w) for w in I]
        if ty[0] in ('P','G'):return [(vec(4),vec(len(I))@I) for _ in range(count(ty))]
        return []
    for x,y in marks(row,Y):
        for z in Z:put(B,prod(x,y,z),p)
    for x,z in marks(col,Z):
        for y in Y:put(B,prod(x,y,z),p)
    D=N-count(row)*c-count(col)*b
    return prefixes(B,N,D,p,vec,prod,A,b,c)

def main():
    J=[(v,pad,0,e,'joint') for v in range(4,8) for pad in range(2) for e in range(4)] + [(v,pad,1,0,'cross') for v in range(4,8) for pad in range(2)]
    # ordinary S4 diagonal is jet(4,0,0,0); all crosses divisible by 4.
    C=[(('P',1),('P',1)),(('P',1),('S',4)),(('S',4),('S',4))]
    C += [(('S',h),('S',4)) for h in range(5,8)] + [(('G',h),('S',4)) for h in range(5,9)]
    C += [(('S',h),('U',4)) for h in range(4,8)] + [(('G',h),('U',4)) for h in range(5,9)]
    C += [(('S',4),('U',e)) for e in range(1,4)] + [(('P',1),('U',e)) for e in range(1,5)]
    n=0;retry_count=0
    for p in (101,1009):
        for fn,cs in ((jet,J),(cross,C)):
            for i,args in enumerate(cs):
                for retry in range(20):
                    seed=20261208+1000*i+retry
                    err=fn(*args,p,seed)
                    if err is None:print('PASS',fn.__name__,args,p,seed,flush=True);n+=1;break
                    print('RETRY',fn.__name__,args,p,seed,err,flush=True);retry_count+=1
                else:raise RuntimeError((fn.__name__,args,p,err))
    print('SUCCESS',n,'of',2*(len(J)+len(C)),'retries',retry_count,flush=True)
