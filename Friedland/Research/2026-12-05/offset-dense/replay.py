"""Small exact, dependency-free replay of dense label isolation and arithmetic."""
from random import Random

def rank(rows,n,p):
    a=[[x%p for x in r] for r in rows]; i=0
    for j in range(n):
        k=next((k for k in range(i,len(a)) if a[k][j]),None)
        if k is None:continue
        a[i],a[k]=a[k],a[i]; inv=pow(a[i][j],-1,p)
        a[i]=[x*inv%p for x in a[i]]
        for k in range(i+1,len(a)):
            c=a[k][j]
            if c:a[k]=[(x-c*y)%p for x,y in zip(a[k],a[i])]
        i+=1
        if i==len(a):break
    return i

def product_eval(t,roots,p):
    v=1
    for r in roots:v=v*(t-r)%p
    return v

def witness(D,e,d,m,groups,p):
    t=[];v=[]
    for x in range(1,p):
        y=pow(x,D,p)
        if y not in v:t.append(x);v.append(y)
        if len(t)==d:break
    assert len(t)==d
    rows=[];ptr=0;loads=[0]*d
    for j,(B,C) in enumerate(groups):
        cap=min(d,B*min(D,d)+C*min(e,d))
        slots=[(ptr+k)%d for k in range(cap)];ptr+=cap
        for k in slots:loads[k]+=1
        pos=0;x=[pow(j+1,k,p) for k in range(m)]
        for kind,count,size in [(0,B,min(D,d)),(1,C,min(e,d))]:
            for _ in range(count):
                use=slots[pos:pos+size];pos+=len(use)
                use+= [k for k in slots if k not in use][:size-len(use)]
                assert len(use)==size
                nodes=v if kind==0 else t
                roots=[nodes[k] for k in range(d) if k not in use]
                factor=t if kind==0 else v
                assert len(roots)<(e if kind==0 else D)
                for i in range(D if kind==0 else e):
                    c=[pow(factor[k],i,p)*product_eval(nodes[k],roots,p)%p for k in range(d)]
                    rows.append([y*z%p for y in x for z in c])
        assert pos==cap
    expected=min(m*d,sum(loads));assert expected==sum(min(m,l) for l in loads)
    assert rank(rows,m*d,p)==expected
    if rows:assert rank(list(map(list,zip(*rows))),len(rows),p)==expected

if __name__=='__main__':
    r=Random(20261205);nw=0;na=0
    for p in (1009,1013):
        for _ in range(60):
            D=r.randint(2,6);e=r.randint(2,6);d=r.randint(1,D+e-2);m=r.randint(1,7)
            groups=[(r.randint(0,2),r.randint(0,2)) for _ in range(r.randint(1,9))]
            witness(D,e,d,m,groups,p);nw+=1
    for _ in range(20000):
        D=r.randint(2,1000);e=r.randint(2,1000);d=r.randint(0,D+e-2);s=D*e-d;a=r.randint(1,D*e+10);B=r.randint(0,2000);C=r.randint(0,2000)
        surplus=D*(s+B)+e*(s+C)+(a-2)*s-a*D*e
        waste=s*(D+e-2-d)+B*max(0,D-d)+C*max(0,e-d)
        n=max(0,d*max(0,a-s)-B*min(D,d)-C*min(e,d))
        assert n==max(0,waste-surplus) and waste>=0
        if waste==0:assert d==D+e-2
        na+=1
    print('PASS compact replay: explicit label-isolation',nw,'waste identities',na)
