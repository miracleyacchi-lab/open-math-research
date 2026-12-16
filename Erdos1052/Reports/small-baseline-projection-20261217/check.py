from math import gcd
P=(3,5,7,11,13)
M=10**12+8
for p in P:
    vals=[]
    for c in range(1,256,2):
        order=1; es=[0]
        for k in range(2,65):
            mod=1<<k
            new=order if pow(p,order,mod)==1 else 2*order
            es=[e+i*order for e in es for i in range(new//order)
                if pow(p,e+i*order,mod)==(-c)%mod]
            order=new
            if not es: break
        if es: vals.append((min(es),c))
    v=min(vals); assert v[0]>M
    print(p,*v)
n=0
for m in range(6,64):
    for j in range(1,9):
        for p in P:
            z=p; T=1<<(m+j)
            while z<T:
                assert T-z>=1<<j
                z*=p
            n+=1
print('small bridge cases',n)
for z,a,b in [(511,7,73),(262141,11,23831),(524283,3,174761),(262081,137,1913)]:
    assert z==a*b and gcd(a,b)==1 and min(a,b)>1
assert 31+1==32 and 61+1==2*31 and 121+1==2*61 and 241+1==2*121
assert 241==(2**12+1)//17
print('small certificates 4; m=4 example PASS')
# Independent replay of previous scale-eight residue certificate.
C=60060; B=15015; count=eligible=mx=0
for m in range(C):
    if m%4 or m%3!=1 or m%5 not in (0,2,3): continue
    count+=1
    def options(z):
        if gcd(m+z,B)!=1: return set()
        u=tuple((pow(2,m+z,p)-1)%p for p in P)
        if 0 in u: return set()
        def go(z,u,w):
            ans={w}
            for h in range(1,9-z,2):
                v=tuple(((1<<h)*x-1)%p for x,p in zip(u,P))
                if 0 not in v: ans|=go(z+h,v,w+(1<<(8-z-h)))
            return ans
        return go(z,u,1<<(8-z))
    S=options(1)
    if not S: continue
    eligible+=1
    for z in (3,5,7):
        S={a+b for a in S for b in options(z)|{0} if a+b<256}
    if S: mx=max(mx,max(S))
assert (count,eligible,mx)==(3003,2160,250)
print('scale eight',count,eligible,mx)
