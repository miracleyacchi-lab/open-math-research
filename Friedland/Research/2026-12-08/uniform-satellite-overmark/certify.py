"""Exact finite templates for uniform 3-slice overmarked tangents."""
import random,itertools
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
    return vec,prod,np.eye(3,dtype=np.int64),np.eye(b,dtype=np.int64),np.eye(c,dtype=np.int64)

def prefixes(B,N,D,p,vec,prod,A,b,c):
    if len(B)!=N-D:return ('base',len(B),N-D)
    for e in range(1,(D+2)//3+1):
        y,z=vec(b),vec(c)
        for x in A:put(B,prod(x,y,z),p)
        if len(B)!=min(N,N-D+3*e):return ('prefix',e,len(B),min(N,N-D+3*e))
    return None

def jet(h,j,e,mode,p,seed):
    t0=h if h<=5 else 8;v0=3*h-2*t0;core=3*h*h-t0*(2*h+1)
    b=h+2*j;c=b+e;N=3*b*c;B={};pts=[]
    vec,prod,A,Y,Z=context(b,c,p,seed)
    if h<=5:
        for i in range(h):pts.append((vec(3),Y[i],Z[i],None,None,-1))
    else:
        for _ in range(t0):pts.append((vec(3),vec(h)@Y[:h],vec(h)@Z[:h],None,None,-1))
    for s in range(j):
        I=list(range(h+2*s,h+2*s+2))
        for _ in range(3):pts.append((vec(3),vec(2)@Y[I],vec(2)@Z[I],vec(h)@Y[:h],vec(h)@Z[:h],s))
    for x,y,z,dy,dz,s in pts:
        for a in A:put(B,prod(a,y,z),p)
        for w in Y:put(B,prod(x,w,z),p)
        for w in Z:put(B,prod(x,y,w),p)
    D0=core+2*v0*j+e*(3*h-t0+3*j)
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
        if len(C)!=12 or len(B)!=old+3:return ('jet',s,len(C),len(B)-old)
    D=D0-3*j
    if mode=='cross':
        for a in A:
            for y in Y[:h]:
                for z in Z[:h]:put(B,prod(a,y,z),p)
        D-=core
    return prefixes(B,N,D,p,vec,prod,A,b,c)

# S: singleton coordinate marks, P: independent marked pair blocks, U: no marks,
# G: general anchor of width 6 with eight marks.
def width(ty):return ty[1]*(2 if ty[0]=='P' else 1)
def count(ty):return 8 if ty[0]=='G' else ty[1]*(3 if ty[0]=='P' else (0 if ty[0]=='U' else 1))
def cross(row,col,p,seed):
    b,c=width(row),width(col);N=3*b*c;B={}
    vec,prod,A,Y,Z=context(b,c,p,seed)
    def marks(ty,I):
        if ty[0]=='S':return [(vec(3),w) for w in I]
        if ty[0]=='P':return [(vec(3),vec(2)@I[2*j:2*j+2]) for j in range(ty[1]) for _ in range(3)]
        if ty[0]=='G':return [(vec(3),vec(len(I))) for _ in range(8)]
        return []
    for x,y in marks(row,Y):
        for z in Z:put(B,prod(x,y,z),p)
    for x,z in marks(col,Z):
        for y in Y:put(B,prod(x,y,z),p)
    D=N-count(row)*c-count(col)*b
    return prefixes(B,N,D,p,vec,prod,A,b,c)

def main():
    J=[(h,j,e,'joint') for h in (3,4,5,6) for j in (0,1,2) for e in (0,1,2)] + [(h,3,0,'cross') for h in (3,4,5,6)]
    C=[(('P',1),('P',1))]+[(('P',j),('S',3)) for j in (1,2,3)]+[(('S',h),('S',3)) for h in (3,4,5)]+[(('S',h),('U',e)) for h in (3,4,5) for e in (1,2,3) if e==3 or h==3]+[(('P',j),('U',e)) for j in (1,2,3) for e in (1,2,3)]+[(('G',6),('U',3))]
    n=0;retries=0
    for p in (101,1009):
        for fn,cs in ((jet,J),(cross,C)):
            for i,args in enumerate(cs):
                for retry in range(30):
                    seed=20261208+1000*i+retry;err=fn(*args,p,seed)
                    if err is None:print('PASS',fn.__name__,args,p,seed,flush=True);n+=1;break
                    print('RETRY',fn.__name__,args,p,seed,err,flush=True);retries+=1
                else:raise RuntimeError((fn.__name__,args,p,err))
    print('SUCCESS',n,'of',2*(len(J)+len(C)),'retries',retries,flush=True)
if __name__=='__main__':main()
