from math import gcd,lcm
from functools import lru_cache
from collections import Counter
from prior import params,layout,feasible,cd

@lru_cache(None)
def lower_dims(D,d,L,u,j):
    out=[]
    for i in range(L+1):
        T=min(D,(d+u)*i); Q=D-T
        t=min(L,Q//d)
        extra=max(0,j-(d-Q%d)) if t<L else 0
        out.append(T+j*t+extra)
    assert out[0]==L*j and all(0<=x<=D for x in out)
    return tuple(out)

@lru_cache(None)
def cost(D,d,L,u,j,l):
    A=lower_dims(D,d,L,u,j); Q0=j*L; N=D-Q0
    if N<l:return None
    states={(0,0,0):0}
    for i in range(1,L+1):
        nex={}; ci=max(0,A[i]-Q0)
        for (prev,s,z),val in states.items():
            for rho in range(prev,min(u,l)+1):
                ns=min(l,s+rho)
                if l-ns>D-A[i]:continue
                nz=max(z,ci-ns) if ns<l else 0
                nv=val+d*rho+(ns-s)*z
                key=(rho,ns,nz)
                if nv<nex.get(key,10**30):nex[key]=nv
        states=nex
        if not states:return None
    return min(val+(l-s)*z for (prev,s,z),val in states.items())

@lru_cache(None)
def C(D,d,L,u,j,l):
    val=cost(D,d,L,u,j,l)
    return None if val is None else l*(D-j*L-l)-val

def strong(z,lay,delta,max_left=6):
    if delta==0:return True
    if not feasible(z,lay,delta):return False
    S,D,r,L,e,u,q,h,B1,B=z; d=D-S
    f,w,v,slack=lay
    if not v:return True
    p=cd(delta,f);ell=cd(slack+delta,w)
    for j in range(1,p+1):
        for l in range(1,min(ell,max_left)+1):
            cap=C(D,d,L,u,j,l)
            if cap is None or j*(h-p)<v*(l*(ell-l)-cap):return False
    return True

def main():
    cnt=Counter();examples=[];perfect=[];onlyleft=[];small=[]
    for a in range(4,31):
      for b in range(a,101):
       for d in range(2,b-1):
        z=params(a,b,d)
        if z is None:continue
        S,D,r,L,e,u,q,h,B1,B=z
        lo=max(b,(r-1)*S//(D+1)+1);hi=min((a-1)*(b-1),r*S//D)
        for c in range(lo,hi+1):
            lay=layout(z,b,r,r-c,True)
            if lay is None:continue
            cnt['eligible']+=1;G=lcm(gcd(r,a),gcd(r,b),gcd(r,c))
            prev=not feasible(z,lay,G);new=not strong(z,lay,G)
            cnt['previous_zero']+=prev;cnt['new_zero']+=new
            if not prev and new:
                cnt['additional_zero']+=1;cnt['perfect']+=int(r*S==c*D);cnt['B<e']+=int(B1<e)
                row=(a,b,c,r,d,L,e,u,q,h,B1,*lay,G)
                if len(examples)<20:examples.append(row)
                if not strong(z,lay,G,1):cnt['left1_also']+=1
                else:
                    cnt['requires_left_ge2']+=1
                    if len(onlyleft)<30:onlyleft.append(row)
                if r*S==c*D and len(perfect)<15:perfect.append(row)
                if r*d<=800 and len(small)<40:small.append(row)
    print(dict(cnt));print('examples',examples);print('left >=2',onlyleft);print('perfect',perfect);print('small',small);print('cache',cost.cache_info())
if __name__=='__main__':main()
