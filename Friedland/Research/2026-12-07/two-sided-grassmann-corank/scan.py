from math import gcd,lcm
from collections import Counter

def cd(a,b): return -(-a//b)

def params(a,b,d):
    S=a+b-2;D=S+d;r=a*b-D;L,e=divmod(D,d);u=min(a-3,b-d-1)
    if not (4<=a<=b and 2<=d<=b-2 and 0<e<d and r>=b):return None
    q,h=divmod(d-e,e)
    terms=[(u*i,min(L,(D-(d+u)*i)//d)) for i in range(L+1) if (d+u)*i<D]
    B=tuple(min(x+j*y for x,y in terms) for j in range(1,h+1))
    b1=min(x+y for x,y in terms)
    im=min(L,(D-1)//(d+u));assert b1==(L if u>=2 else L+(e-im)//d)
    return S,D,r,L,e,u,q,h,b1,B

def layout(z,b,m,k,relaxed=False):
    S,D,r,L,e,u,q,h,B1,B=z;d=D-S
    assert 1<=m<=r and cd(m*d,D)<=k<=m
    f=m-k*L
    if f<=0:return (0,0,0,0)
    if (L*u<e and (q>0 or not relaxed)) or L+1+q*L>b:return None
    w=k-f*(q+1);assert w*e>=f*h
    v=min(w,(b-L-1)//L-q);assert v>=0
    return f,w,v,w*e-f*h

def old_cap(z,lay):
    *_,e,u,q,h,B1,B=z
    f,w,v,slack=lay
    return f*max(0,h-v*max(0,B1-e+1))

def feasible(z,lay,delta):
    if delta==0:return True
    *_,e,u,q,h,B1,B=z
    f,w,v,slack=lay
    if delta>f*h or f==0 or w==0:return False
    P=cd(delta,f);T=cd(slack+delta,w)
    if T>e:return False
    return all(j*(h-P)>=v*max(0,T+B[j-1]-e) for j in range(1,P+1))

def new_cap(z,lay):
    f,w,v,slack=lay
    hi=old_cap(z,lay);lo=0
    while lo<hi:
        mid=(lo+hi+1)//2
        if feasible(z,lay,mid):lo=mid
        else:hi=mid-1
    return lo

def feasible_one(z,lay,delta):
    *_,e,u,q,h,B1,B=z;f,w,v,slack=lay
    if delta==0:return True
    if delta>f*h or not f or not w:return False
    P=cd(delta,f);T=cd(slack+delta,w)
    return T<=e and h-P>=v*max(0,T+B1-e)

def main():
    cnt=Counter();examples=[];small=[];both=[];onlyhigher=[];Blt=[];relax=[]
    for a in range(4,31):
        for b in range(a,101):
            for d in range(2,b-1):
                z=params(a,b,d)
                if z is None:continue
                S,D,r,L,e,u,q,h,B1,B=z
                lo=max(b,(r-1)*S//(D+1)+1);hi=min((a-1)*(b-1),r*S//D)
                if lo>hi:continue
                for c in range(lo,hi+1):
                    lay=layout(z,b,r,r-c,True)
                    if lay is None:continue
                    f,w,v,slack=lay
                    G=lcm(gcd(r,a),gcd(r,b),gcd(r,c))
                    oldlay=layout(z,b,r,r-c)
                    old=None if oldlay is None else old_cap(z,oldlay)
                    old2=old_cap(z,lay)
                    new0=old2==0 or not feasible(z,lay,1)
                    newG=old2<G or not feasible(z,lay,G)
                    old0=old is not None and old==0
                    oldG=old is not None and old<G
                    cnt['eligible']+=1;cnt['old_direct']+=old0;cnt['old_with_gcd']+=oldG
                    cnt['new_direct']+=new0;cnt['new_with_gcd']+=newG
                    if old2>0:
                        cap=new_cap(z,lay)
                        cnt['strict_cap_improve_same_layout']+=cap<old2
                        if cap<old2 and B1<e:cnt['B1<e strict_cap_improve']+=1
                    if not oldG and newG:
                        cnt['extra_with_gcd']+=1
                        cnt['extra_perfect']+=int(r*S==c*D)
                        cnt['extra_B1<e']+=int(B1<e)
                        cnt['extra_no_old_layout']+=int(old is None)
                        cnt['extra_direct']+=new0
                        cap=new_cap(z,lay)
                        row=(a,b,c,r,d,L,e,u,q,h,B1,f,w,v,slack,old,cap,G)
                        if len(examples)<15:examples.append(row)
                        if B1<e and len(Blt)<15:Blt.append(row)
                        if old is None and len(relax)<15:relax.append(row)
                        if old is not None and new0 and r*d<=1000 and len(small)<30:small.append(row)
                        if old is not None and B1<e and r*d<=1000 and len(both)<20:both.append(row)
                        if G<=old2 and feasible_one(z,lay,G) and not feasible(z,lay,G):
                            cnt['extra_requires_higher_source_dimension']+=1
                            if len(onlyhigher)<15:onlyhigher.append(row)
    print(dict(cnt),flush=True)
    for name,rows in [('examples',examples),('B1<e',Blt),('small direct',small),('small B1<e',both),('relaxed q=0',relax),('requires higher',onlyhigher)]:print(name,rows,flush=True)

if __name__=='__main__':main()
