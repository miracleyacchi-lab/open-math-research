from math import gcd,lcm
from functools import lru_cache
from collections import Counter
from flexible import opt_layouts,ok
from prior import params,layout,feasible,cd

@lru_cache(None)
def projection_cap(h,v,e,ell,B):
    if h==0:return 0
    if v==0:return h
    lo,hi=0,h
    while lo<hi:
        mid=(lo+hi+1)//2
        if all(j*(h-mid)>=v*max(0,ell+B[j-1]-e) for j in range(1,mid+1)):lo=mid
        else:hi=mid-1
    return lo

def mixed_balanced(a,b,d,r,D,L,e,u,q,k,delta):
    f=r-k*L
    qmax=min(q,(b-L-1)//L) if L*u>=e else 0
    if f<=1 or qmax<1:return None
    terms=[(u*i,min(L,(D-(d+u)*i)//d)) for i in range(L+1) if (d+u)*i<D]
    Bs=tuple(min(x+j*y for x,y in terms) for j in range(1,d-e+1))
    slack=k*D-r*d;cap0=(b-L-1)//L
    for Q in range(qmax):
        h0=d-e-Q*e;h1=h0-e
        # t sources with Q+1 private groups, f-t with Q groups
        for t in range(1,f):
            w=k-f*(Q+1)-t
            if w<=0:continue
            ell=cd(slack+delta,w)
            if ell>e:return Q,t,f,w,ell,0
            p0=projection_cap(h0,min(w,cap0-Q),e,ell,Bs)
            p1=projection_cap(h1,min(w,cap0-Q-1),e,ell,Bs)
            cap=(f-t)*p0+t*p1
            if cap<delta:return Q,t,f,w,ell,cap
    return None

def main():
    cnt=Counter();examples=[];perfect=[];direct=[]
    for a in range(4,21):
      for b in range(a,61):
       for d in range(2,b-1):
        z=params(a,b,d)
        if z is None:continue
        S,D,r,L,e,u,q,h,B1,B=z
        lo=max(b,(r-1)*S//(D+1)+1);hi=min((a-1)*(b-1),r*S//D)
        for c in range(lo,hi+1):
            k=r-c;f=r-k*L;G=lcm(gcd(r,a),gcd(r,b),gcd(r,c))
            if f<=0:continue
            opts=opt_layouts(a,b,d,r,D,L,e,u,q,k)
            if not opts:continue
            cnt['eligible_nontrivial']+=1
            if any(not ok(e,x,G) for x in opts):cnt['uniform_zero']+=1;continue
            mix=mixed_balanced(a,b,d,r,D,L,e,u,q,k,G)
            if mix is None:continue
            cnt['mixed_extra']+=1;cnt['perfect']+=int(r*S==c*D)
            row=(a,b,c,r,d,L,e,u,q,h,G,mix)
            if len(examples)<30:examples.append(row)
            if r*S==c*D and len(perfect)<15:perfect.append(row)
            mix1=mixed_balanced(a,b,d,r,D,L,e,u,q,k,1)
            if mix1 is not None:
                cnt['mixed_direct']+=1
                if len(direct)<15:direct.append((row,mix1))
    print(dict(cnt));print('examples',examples);print('perfect',perfect);print('direct',direct);print('cache',projection_cap.cache_info())
if __name__=='__main__':main()
