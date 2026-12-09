from functools import lru_cache
from fractions import Fraction as Q
from itertools import product

def R(a,m): return (a*m*m+a+2*m-3)//(a+2*m-2)
@lru_cache(None)
def menus(S,G):
    # one minimum-label partition for each maximum allowed group size
    tab=[()] + [None]*(S//2)
    for j in range(1,len(tab)):
        tab[j]=min((tab[j-g*(g-1)//2]+(g,) for g in range(2,G+1) if g*(g-1)//2<=j),key=lambda x:(sum(x),max(x),len(x)))
    return tab[-1]
@lru_cache(None)
def bound(k,u,G,h):
    best=0
    for c in range(min(k,h)+1):
        if G==1 and c:continue
        n=k-c
        for x in range(min(n,u,h-c)+1):
            for y in range(min(n,u,h-c-x)+1):
                for z in range(min(u-x,u-y,h-c-x-y)+1):
                    best=max(best,(2*G-1)*c+2*c*u+x*(n+u-x)+y*(n+u-y)+u*(x+y)-x*y+z*(2*u-x-y-z))
    return best

def fixed(a,m,cap=6):
    r=R(a,m);L=2*m-2;v=m*m-r;sig=r*L-a*v
    Ns=[b*v//L for b in range(2,a,2)]+[r]
    ks=[Ns[0]]+[Ns[i]-Ns[i-1] for i in range(1,len(Ns))]
    Ss=[b*v-N*L for b,N in zip(range(2,a,2),Ns)]+[0]
    assert all(S%2==0 and 0<=S<L for S in Ss)
    paths={1:[]}
    for i,(k,S) in enumerate(zip(ks,Ss)):
        new={}
        if not 2<=k<m:return None
        opts=[()] if not S else set(menus(S,G) for G in range(2,cap+1))
        for gs in sorted(opts,key=lambda x:(max(x,default=1),sum(x),x)):
            B=sum(gs);G=max(gs,default=1);h=2*G-2;r0=r-B;E=r0-k;u=m-k
            if r0<k or S and (B>ks[i+1] or h>=m):continue
            for prev,path in paths.items():
                if E<(u+prev)**2-prev:continue
                if S and not (r0>=h*(2*m-h) or E>=bound(k,u,prev,h)):continue
                new[G]=path+[(k,S,0 if i<len(ks)-1 else sig,gs)]
        paths=new
        if not paths:return None
    return next(iter(paths.values()))

def flexible(a,m,cap=6):
    r=R(a,m);L=2*m-2;v=m*m-r;sig=r*L-a*v
    paths={(0,0,1,0):[]}
    for b in range(2,a+1,2):
        new={}
        for (oldc,oldN,prev,oldB),path in paths.items():
            for c in ([sig] if b==a else range(oldc,sig+1,2)):
                N,S=divmod(b*v+c,L);k=N-oldN
                if not(2<=k<m and oldB<=k):continue
                opts=[()] if not S else set(menus(S,G) for G in range(2,cap+1))
                for gs in sorted(opts,key=lambda x:(max(x,default=1),sum(x),x)):
                    B=sum(gs);G=max(gs,default=1);h=2*G-2;r0=r-B;E=r0-k;u=m-k
                    if r0<k or S and (B>=m or h>=m):continue
                    if E<(u+prev)**2-prev:continue
                    if S and not (r0>=h*(2*m-h) or E>=bound(k,u,prev,h)):continue
                    key=(c,N,G,B)
                    if key not in new:new[key]=path+[(k,S,c,gs)]
        paths=new
        if not paths:return None
    return next(iter(paths.values()))

def audit(a,m,path):
    r=R(a,m);L=2*m-2;v=m*m-r;sig=r*L-a*v
    assert len(path)==a//2 and 0<=sig<a+L and sig%2==0
    N=prevS=prevB=prevc=0;prevG=1
    for i,(k,S,c,gs) in enumerate(path,1):
        N+=k;G=max(gs,default=1);B=sum(gs);u=m-k;r0=r-B;E=r0-k
        assert 2<=k<m and prevB<=k<=r0 and 0<=S<L and S%2==0
        assert S==sum(g*(g-1) for g in gs) and all(2<=g<=6 for g in gs)
        assert 0<=prevc<=c<=sig and c%2==0 and S==2*i*v-N*L+c
        assert 2*v-k*L+prevS==S+prevc-c
        assert E>=(u+prevG)**2-prevG
        if S:
            h=2*G-2
            assert 1<=h<m
            assert r0>=h*(2*m-h) or E>=bound(k,u,prevG,h)
        prevS,prevc,prevG,prevB=S,c,G,B
    assert N==r and prevS==prevB==0 and prevc==sig

if __name__=='__main__':
    n=blocks=0;bad=[]
    for a in range(22,40,2):
        b=[]
        for m in range(a,2*a):
            path=fixed(a,m) or flexible(a,m)
            if path is None:b.append(m);bad.append((a,m));continue
            audit(a,m,path);n+=1;blocks+=len(path)
        print(a,'near-square missing',b,flush=True)
    print('PASS',n,'blocks',blocks,'missing',bad,flush=True)
    # Analytic bound polynomials: positive at endpoints, positive derivatives thereafter.
    for A,P in [(22,[(Q(11,20),-Q(22,3),-15),(Q(4,5),-Q(55,3),24)]),(40,[(Q(13,75),-Q(299,50),-Q(759,25)),(Q(1,3),-Q(127,10),Q(196,5))])]:
        for x,y,z in P:
            assert x>0 and 2*x*A+y>0 and x*A*A+y*A+z>0
    print('ANALYTIC_ENDPOINTS_PASS')

    # Exact finite anchor lists for every smaller even axis, using the proved border.
    for a in range(8,22,2):
        d=a//2-1;T={16:240,18:77,20:54}.get(a,4*d**3+4*d*d+4*d+10)
        aa=[m for m in range(a,T) if m<a+2 or R(a,m)<R(a,m-2)+a]
        bad=[];blocks=0
        for m in aa:
            path=fixed(a,m) or flexible(a,m)
            if path is None:bad.append(m)
            else:audit(a,m,path);blocks+=len(path)
        print('ANCHORS',a,'tail',T,'count',len(aa),'schedules',len(aa)-len(bad),'blocks',blocks,'literal',bad,flush=True)
