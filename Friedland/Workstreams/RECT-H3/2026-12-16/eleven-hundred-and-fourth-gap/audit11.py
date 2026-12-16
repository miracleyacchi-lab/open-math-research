#!/usr/bin/env python3
"""Usage: python3 -B audit11.py ../first-gap-and-widthfree-third
Independent integer replay of every GATES and SECTOR witness. No external Python modules. Node is required.
"""
from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import Path
import json, subprocess, sys
assert __debug__ and len(sys.argv)==2

def frozen(name, digest):
    data = (Path(sys.argv[1])/name).read_bytes()
    assert sha256(data).hexdigest()==digest, name
    return data.decode("utf-8")

src = frozen("third.py","fb40b33958061044f1d03c06cd733cfce1db4f19f29c15887fed1706a881f945")
third = {"__name__":"third"}
exec(src,third)
src = frozen("nine-ten.py","b686583b94de1fe2414976d2d93a4f4447fc969e87c5b6a0a6fc16bd0f1d6ff7")
sector = {}
exec(src.split("special=[")[0],sector)
src = frozen("nine-ten.js","0d5a45b48f5d7a05e3b615af0aadb95fbbd95ef533758aa665d2d24a98ec0e95")
js = src.split("function runApp")[0] + """
function smaller(a,b,c){
    let t=c-(a+b-2),s=sieve(a,b,c,{steps:20});
    if(s==='fail')for(let rot=0;rot<a&&s==='fail';rot++)s=sieve(a,b,c,{steps:64,rot});
    if(s==='fail'&&['rep','mix'].includes(targeted(a,b,t).v))s='charged';
    if(s==='zero'||s==='fail')return 'rank';
    return s;
}
const triples=JSON.parse(require("fs").readFileSync(0,"utf8"));
let witness=null;
console.log(JSON.stringify(triples.map(x=>{
  witness=null;
  let gate=smaller(...x);
  return [gate,witness];
})));
"""


for gate in ["mix","rep"]:
    old='if(ok){return "' +gate+ '"}'
    assert js.count(old)==1
    js=js.replace(old,'if(ok){witness=["'+gate+'",ys.slice(),all(del)];return "' +gate+'"}')
from functools import lru_cache

def cdiv(x,y):
    return -((-x)//y)

def lone(k,l,p,n):
    if min(k,l)<=0: return 0
    if p<=l or k<=n:return min(k,n)*min(p,l)
    return min(p*n,l*max(n,min(k,p-3)))

@lru_cache(maxsize=200000)
def joint(k,l,p,n,q,h):
    if min(k,l)<=0:return 0
    if k<=min(n,h):return k*min(l,p+q)
    if min(p,q)>=l and (p-3)*l>=p*n and (q-3)*l>=q*h:
        return min(k*l,p*n+q*h)
    cuts={0,k,n,k-h,p-3,k-q+3,p*n//l,cdiv(p*n,l),k-q*h//l,k-cdiv(q*h,l)}
    value=max(lone(u,l,p,n)+lone(k-u,l,q,h) for u in cuts if 0<=u<=k)
    if k<=n:value=max(value,k*min(p,l)+lone(k,l-p,q,h))
    if k<=h:value=max(value,k*min(q,l)+lone(k,l-q,p,n))
    return value

def mixed(a,b,M,K,d,e,p,q,r,eps):
    for i in range(a):
        assert 2*d[i]<=M[i] and min(p[i],q[i])>=d[i]+1
        assert sum(sorted([M[i]+M[u]-b for u in range(a) if u!=i])[-3:])<=M[i]
    for g in range(a):
        i=g-2;j=g-3
        k=K[g];l=e[g]
        assert max(p[i],q[i],p[j],q[j])<=k
        A,B=p[i],q[j]
        n,h=d[i]+1,d[j]+1
        T=A*n+B*h
        s,u=eps[i]*(n-r[i]),eps[j]*(1+r[j])
        H=T+s+u
        assert H<=k*l and joint(k,l,A,n,B,h)>=T
        assert k+joint(k,l-1,A,n,B,h)>=T+max(s,u)
        assert 2*k+joint(k,l-2,A,n,B,h)>=H
        blocks=[(q[i],d[i]),(p[j],d[j])]
        for w in range(g+1,g+a-3):
            v=w%a
            blocks.extend([(p[v],d[v]),(q[v],d[v])])
        loads=sorted([m for m,o in blocks],reverse=True)
        caps=sorted([m-o for m,o in blocks])
        c=total=0
        for cap,load in zip(caps,loads):
            c+=cap;total+=load
            if c>=k:break
            R=c*l+joint(k-c,l,A,n,B,h)
            if R>=k*l:break
            assert R>=min(k*l,H+total)

def repeated(a,b,M,K,d,e,p,q,r,eps,N,s):
    for g in range(a):
        i=g-2;j=g-3
        k=K[g];l=e[g];n=d[i]+1
        assert p[i]>=max(K)
        if eps[i]:
            assert p[i]>=2*d[i]-r[i]
            deficit=K[(g+1)%a]-p[i]+d[i]-r[i]
            if deficit>0:
                assert p[i]>=2*d[i] and deficit<=d[i+1]+1 and p[i+1]>=e[(g+1)%a]
                flags["deficient donors"]+=1
        P=p[i]+eps[i];star=l-q[j]-eps[j]
        delta=N[g]-P-q[j]-eps[j]-s[g]
        assert star>0 and delta>=0 and 2*P<=5*star and p[i]>=k+(3 if P<=2*star else 5)
        assert k*l-delta==P*n-r[i]+q[j]*(d[j]+1)+eps[j]*(r[j]+1)
        assert k*star>=P*n or (k>n and p[i]-l>=3*q[j]+1 and delta>=r[i]+q[j]*(n-d[j]))
        if delta<(a-3)*k:
            v=cdiv(k*l-p[i]*n,l)
            assert 0<=v<=k and l<=p[i] and delta>=(a-3)*v and all(p[w]>=2*d[w]+v for w in range(a))
            flags["smaller endpoints"]+=1

def arithmetic(a,b,c,answer):
    gate,info=answer
    L=a+b-2;R=cdiv(a*b*c,L+c)
    t=c-L
    if gate=="rank":
        pair=sector["fast"](a,b,t)
        if pair is None:
            flags["other"]+=1
            return
        M,P=pair
        assert len(M)==len(P)==a and all(len(row)==a for row in P)
        assert all(type(z)==int for z in M+sum(P,[]))
    
        assert 0<min(M)<=max(M)<b and sum(M)==R and 2*min(M)>=b
        d=[M[i]+M[(i+1)%a]-b for i in range(a)]
        assert 0<=min(d)<=max(d)<b-max(M)
        for h in range(a):
            assert max(0,sum(P[h]))<=M[h] and min(P[h])>=0 and P[h][h]==P[h][(h+1)%a]==0
        for g in range(a):
            e=c-M[g]-M[g-1];K=b-M[g]
            assert e>0
            big=small=k=0
            ordinary=R-M[g]-M[g-1]
            for i in range(a):
                w=P[i][g]
                if w==0:continue
                n=1+d[i]
                assert 2<=n<=w
                if w<e:k+=n;small+=w*n
                else:
                    assert w==e or w>=3+(w*n+e-1)//e
                    big+=w*n
                ordinary-=w
            assert 0<=k<=K and ordinary>=0 and small+min(big,e*(K-k))+ordinary>=K*e
        flags["sector"]+=1
        return
    if gate=="div":
        assert R%a==0
        flags["div"]+=1
        return
    if gate=="four":
        assert b>=3*t+8 and R==cdiv(a*(2*b+t),4)
        flags["four"]+=1
        return
    which,y,s=info
    assert which in ("mix","rep") and gate in (which,"charged")
    assert len(y)==len(s)==a and min(y)>=0 and min(s)>=0 and sum(s)==R*(L+c)-a*b*c
    M=[(i+1)*R//a-i*R//a for i in range(a)]
    K=[b-z for z in M]
    d=[M[i]+M[(i+1)%a]-b for i in range(a)]
    N=[R-M[g]-M[g-1] for g in range(a)]
    e=[c-M[g]-M[g-1] for g in range(a)]
    assert 2*min(M)>b and min(d)>=2 and min(e)>0
    assert all(d[g-2]<min(K[g],K[(g+1)%a]) for g in range(a))
    for g in range(a):
        i=g-2
        assert y[i]-y[i-1]==M[i]*d[i]-(K[g]*e[g]-N[g]+s[g])
    q=[t//z for t,z in zip(y,d)]
    r=[t%z for t,z in zip(y,d)]
    eps=[int(t>0) for t in r]
    p=[x-u-v for x,u,v in zip(M,q,eps)]
    assert min(p)>0
    if which=="mix":
        mixed(a,b,M,K,d,e,p,q,r,eps)
    else:
        repeated(a,b,M,K,d,e,p,q,r,eps,N,s)
    flags[which+(" charged" if gate=="charged" else "")]+=1

flags=Counter()
narrow=[]
for b in range(11,70):
    L=b+9
    intervals=defaultdict(list)
    for c in range(L+3,10*(b-1)):
        E=11*b*L//(L+c)
        if E>3*b: intervals[E].append(c)
    for E,C in intervals.items():
        v,gate,k,t=third["classify"](11,b,E,min(C),max(C))
        if gate=="rank": narrow.append((11,b,v))

wide=[(11,b,c) for b in range(70,600) for c in range(b+12,2*(b+9)-5)]
for name,cases in (("narrow",narrow),("middle",wide)):
    flags.clear()
    result=json.loads(subprocess.check_output(["node","-e",js],input=json.dumps(cases).encode()))
    assert len(cases)==len(result)
    for x,y in zip(cases,result):
        arithmetic(*x,y)
    print(name,len(cases),sorted(flags.items()),flush=True)
