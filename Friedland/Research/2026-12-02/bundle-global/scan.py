"""Scan all rank plateaus in a small ordered critical box, with honest scope."""
from verify import *

def split(a,b,r,p,seed):
    rng=np.random.default_rng(seed);iv=np.array([0]+[pow(i,-1,p) for i in range(1,p)],np.int64)
    X=rng.integers(1,p,(r,a),dtype=np.int64);Y=rng.integers(1,p,(r,b),dtype=np.int64);T=rng.choice(np.arange(p,dtype=np.int64),r,replace=False)
    A=np.eye(a,dtype=np.int64);B=np.eye(b,dtype=np.int64);V=null(np.einsum('ri,rj->rij',X,Y).reshape(r,a*b),p,iv);d=a*b-r;s=a+b-2
    if V.shape[1]!=d:return None
    U=[]
    for x,y in zip(X,Y):
        H=np.concatenate([np.einsum('i,lj->lij',x,B).reshape(b,a*b),np.einsum('li,j->lij',A,y).reshape(a,a*b)])@V%p
        R,P=rr(H,p,iv)
        if len(P)!=s:return None
        U.append(R[:s])
    P,deg=module(U,T,d,p,iv)
    return deg

n=filled=bal=exceptions=0;defects=[];bad_balance=[];resamples=0;covered=0
for a in range(3,7):
    for b in range(a,9):
        B=(a-1)*(b-1);s=a+b-2;rs={}
        for c in range(b,B+1):
            r=(a*b*c+s+c-1)//(s+c);rs.setdefault(r,[]).append(c)
        for r,cs in rs.items():
            c=max(cs);d=a*b-r;lo=r*s//d;hi=(r*s+d-1)//d
            # one verified basis supplies all c on the plateau
            p=1009;seed=8911+a*100000+b*1000+r
            for off in range(5):
                deg=split(a,b,r,p,seed+off)
                if deg is not None:break
                resamples+=1
            assert deg is not None
            n+=1;covered+=len(cs);ok=deg.min()>=c;balanced=deg.min()==lo and deg.max()==hi;filled+=bool(ok);bal+=bool(balanced)
            if not balanced:bad_balance.append((a,b,r,lo,hi,deg.min(),deg.max()))
            if not ok:
                missing=[z for z in cs if z>deg.min()]
                ex=[z for z in missing if a==3 and z==b and b%2]
                exceptions+=len(ex)
                again=split(a,b,r,1013,seed+1013)
                defects.append((a,b,r,missing,int(deg.min()),None if again is None else int(again.min())))
                print('DEFICIT',defects[-1],flush=True)
            print('PLATEAU',a,b,r,min(cs),max(cs),'degree_minmax',int(deg.min()),int(deg.max()),'balanced',bool(balanced),flush=True)
print('SUMMARY',n,'plateaus',covered,'formats',filled,'filled_plateaus',bal,'balanced',exceptions,'known_exception_widths','resamples',resamples,flush=True)
print('BAD_BALANCE',bad_balance,flush=True);print('DEFICITS',defects,flush=True)
