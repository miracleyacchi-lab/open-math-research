"""Integer-only external-arm gate. All arithmetic exact."""
from math import gcd

def ceildiv(n,d):return -(-n//d)

def budget(d,b,c,m,ceiling=True):
    if not (d>=3 and d<=m<=b and c>=1):return None
    DM=(d-1)*(c-1)-(m-1);DU=d*c-m
    if min(DM,DU)<0:return None
    qu=DU//d;ku=c-qu;kapu=DU-d*qu
    N=m*DM+(b-m)*kapu
    Q=ceildiv(N,d) if ceiling else N//d
    K=N-(d-1)*Q
    kmin=ceildiv(m-1,d-1)
    if Q<0 or Q>m*(c-1-kmin) or K<DM:return None
    q0,rem=divmod(Q,m)
    qs=[q0+int(i<rem) for i in range(m)]+[qu]*(b-m)
    ks=[c-1-q for q in qs[:m]]+[ku]*(b-m)
    caps=[(d-1)*k-(m-1) for k in ks[:m]]+[kapu]*(b-m)
    assert min(qs)>=0 and min(ks)>=0 and min(caps)>=0 and sum(caps)==K
    return qs,ks,caps

def local(d,b,c,m,extended=True,maxwidth=None):
    if d<2 or m<d:return False
    if maxwidth is not None and d>maxwidth:return False
    if m<=min(b,c):return True
    if not extended or d==2:return False
    if b<c:b,c=c,b
    return budget(d,b,c,m) is not None

def axis_gate(a,b,c,r,mode='extended',return_plan=False):
    L=a+b-2;E=a*b-r;sigma=r*L-c*E
    if E<L or sigma<0:return None if return_plan else False
    cap=min(a,b) if mode!='extended' else max(a,b)
    maxw=min(c,cap,6 if mode=='old' else c)
    opts=[]
    for t in range(2,maxw+1):
        p=ceildiv(t*E,L);s=p*L-t*E
        if p<=min(cap,r) and s<=sigma and local(t,a,b,p,extended=mode=='extended',maxwidth=6 if mode=='old' else None):opts.append((t,p,s))
    if not opts:return None if return_plan else False
    if sigma==0 and not return_plan:
        g=0
        for t,p,s in opts:g=gcd(g,t)
        if c%g:return False
        if any(c%t==0 for t,p,s in opts):return True
    INF=10**30;dp=[0]+[INF]*c;pr=[None]*(c+1)
    for j in range(2,c+1):
        for t,p,s in opts:
            if j>=t and dp[j-t]+s<dp[j] and dp[j-t]+s<=sigma:
                dp[j]=dp[j-t]+s;pr[j]=(t,p)
    if dp[c]>sigma:return None if return_plan else False
    if not return_plan:return True
    plan=[];j=c
    while j:
        t,p=pr[j];plan.append((t,p));j-=t
    return plan

def gate(a,b,c,r,mode='extended',return_plan=False):
    for x,y,z in ((a,b,c),(a,c,b),(b,c,a)):
        res=axis_gate(x,y,z,r,mode,return_plan)
        if res:return ((x,y,z),res) if return_plan else True
    return None if return_plan else False

def scan(amax=16,bmax=40):
    modes=['old','symbolic','extended'];n=perfect=0;counts=[0]*3;pc=[0]*3;examples=[[] for _ in modes];fail=[]
    for a in range(4,amax+1):
        for b in range(a,bmax+1):
            for c in range(b+1,(a-1)*(b-1)):
                L=a+b+c-2;r=ceildiv(a*b*c,L);s=r*L-a*b*c;n+=1;perfect+=s==0
                for i,mode in enumerate(modes):
                    res=gate(a,b,c,r,mode)
                    if res:
                        for j in range(i,3):counts[j]+=1;pc[j]+=s==0
                        if len(examples[i])<12:examples[i].append((a,b,c,r,s,gate(a,b,c,r,mode,True)))
                        break
                else:
                    if len(fail)<8:fail.append((a,b,c,r,s))
    print('scope',n,'perfect',perfect,'counts',counts,'perfect counts',pc)
    for i,e in enumerate(examples):print(modes[i],e)
    print('remaining examples',fail)
if __name__=='__main__':
    import sys
    scan(*map(int,sys.argv[1:]))
