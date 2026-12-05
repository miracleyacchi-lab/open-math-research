from math import gcd,lcm
from functools import lru_cache

def ceildiv(a,b):return -(-a//b)
@lru_cache(None)
def residues(m,n):
    g=gcd(m,n); mod=n//g
    return g,mod,pow(m//g,-1,mod) if mod>1 else 0

def allowed(m,n,s,D,mu):
    g,mod,inv=residues(m,n)
    if D%g:return False
    e=(D//g*inv)%mod
    return mu+((e-mu)%mod)<=s-1

def feasible(n,r,s,m0):
    # perfect + full nc row rank, and final positive scalar corank
    # strict growth starts at most s-1 steps before final
    start=max(m0,r-(s-1))
    cap=s*(s-1)//2
    period=( (1 << (n*(cap//n+1)))-1 )//((1<<n)-1)
    limit=(1<<(cap+1))-1
    states=[1]+[0]*(s-1)
    for m in range(start+1,r+1):
        masks=[0]*s;mask=0
        for v in range(s-1,0,-1):
            mask |= period << ((m*v)%n)
            masks[v]=mask&limit
        nxt=[1]+[0]*(s-1);cum=states[0]
        for v in range(1,s):
            nxt[v]=(cum<<v)&masks[v]
            cum |= states[v]
        states=nxt
    bits=0
    for x in states[1:]:bits|=x
    return {D for D in range(1,cap+1) if (bits>>D)&1}

def direct(a,b,c,r,D,axis):
    return all(allowed(r,n,u+v-2,D,ceildiv(D,r-n)) for u,v,n in axis)

def scan():
    counts=[0]*7; examples=[]; improve=[]
    for a in range(5,19):
      for b in range(a,26):
       for c in range(b,min(60,(a-1)*(b-1))+1):
        den=a+b+c-2; prod=a*b*c
        if prod%den:continue
        r=prod//den
        axis=[(a,b,c),(a,c,b),(b,c,a)]
        G=lcm(gcd(r,a),gcd(r,b),gcd(r,c))
        # baseline perfect nc-full and scalar=nc for prefix <=n+1
        caps=[]; opts=[]
        for u,v,n in axis:
            s=u+v-2; L=max(0,r-n-1); j=min(L,s-1)
            caps.append(j*(s-1)-j*(j-1)//2)
        cap=min(caps)
        base={D for D in range(G,cap+1,G) if direct(a,b,c,r,D,axis)}
        counts[0]+=1
        if not base:counts[1]+=1;continue
        new=base.copy()
        for u,v,n in axis:
            new &= feasible(n,r,u+v-2,min(r,n+1))
            if not new:break
        counts[2]+=1
        if new!=base:counts[3]+=1
        if not new:
            counts[4]+=1
            if len(examples)<25:examples.append((a,b,c,r,G,sorted(base)))
        if max(new,default=0)<max(base):counts[5]+=1;improve.append((max(base)-max(new,default=0),a,b,c,max(base),max(new,default=0)))
        counts[6]+=len(base)-len(new)
    print('perfect total, baseline zero, baseline positive, sets reduced, new zeros, max reduced, excluded positive candidates:',counts)
    print('zero examples:',examples)
    print('largest improvements:',sorted(improve,reverse=True)[:10])
if __name__=='__main__':scan()
