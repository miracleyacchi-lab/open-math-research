from rank2 import *
from collections import defaultdict
B=1<<18
rows=[]
bybase=defaultdict(list)
bytarget=defaultdict(list)
for t in range(3,B,2):
    if len(fac(t))!=1 or not supp(t):continue
    p=next(iter(fac(t)))
    s=supp(t)
    row=(t,p,s)
    rows.append(row)
    bybase[p].append(row)
    for q in s:bytarget[q].append(row)
links=defaultdict(lambda:defaultdict(list))
for q,rr in bytarget.items():
    for row in rr:links[q][row[1]].append(row)
short=[u for u in rows if u[0]<=8192]
bound=sum(max(H(s) for x,p,s in rows if x<=T) for T in (1024,8192,B))
print('height',bound)
for a in range(16,3*bound+6):
    Y=set()
    v=2**a+1
    for p in range(3,B,2):
        if v%p==0:
            Y.add(p)
            while v%p==0:v//=p
        if v==1:break
    extra=2*((v.bit_length()-1)//18)
    need=a+1-extra
    if H(Y)+bound<need:continue
    total=0
    for x,p,s in short:
        if x>1024:break
        for y,q,u in short:
            if y<=x or p==q:continue
            targets=Y|s|u
            missing={p,q}-targets
            choices=links[max(missing)] if missing else bybase
            cand=(w for l in targets if l!=p and l!=q for w in choices.get(l,()))
            for z,l,h in cand:
                if z<=y or l==p or l==q or l not in targets or not missing<=h:continue
                support=targets|h
                if H(support)<need:continue
                N=(2**a+1)*(x+1)*(y+1)*(z+1)
                fixed={p:x,q:y,l:z}
                if any((2**a+1)%t for r,t in fixed.items() if r not in s|u|h):continue
                if any(t%r**fac(N)[r]!=0 for r,t in fixed.items() if r in fac(N)):continue
                heights=H(support-{p,q,l})+sum(((t+1)&-(t+1)).bit_length()-1 for t in fixed.values())
                if heights<need:continue
                if v==1:
                    P,Q=N,2**a*x*y*z
                    for r in support-{p,q,l}:
                        lower=r**fac(N)[r]
                        P*=lower+1
                        Q*=lower
                    if P<2*Q:continue
                total+=1
                if total<=40:print(a,x,y,z,support)
    print(a,total,flush=True)
    assert total==0
print('basis case passed')
