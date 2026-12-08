"""Literal Fourier arm witnesses and exact Laurent-monomial graph rank."""
from math import gcd,isqrt
import random,json
from verify import rank,matrix,independent,expected,factors


def holes(kind,m,upper=False):
    if kind=='cross':
        return m+1,m,m+1,[(i,i+j) for i in range(m) for j in (0,1)]
    if kind=='above':
        return m+1,m,m,[(0,j) for j in range(m)]+[(i,0) for i in range(1,m)]
    assert kind=='below' and m%2==0 and m>=4
    H=[(i,i) for i in range(m)]+[(i,(i+1)%m) for i in range(m)]
    for f in range(2 if upper else 3):
        u,v=f+1,f+m
        if u%2:u,v=v,u
        H.append((v//2,u//2))
    return m-1,m,m,H


def graph_rank(d,p,q,H,symbolic):
    # Columns are surviving Fourier variables. Each has exactly two incidences.
    adj=[[] for _ in range(2*p*q)]
    for i,j in H:
        for e in range(d):
            u=((i+e)%p)*q+j;v=p*q+i*q+(j+e)%q
            w=e if symbolic else int(e==0)
            adj[u].append((v,w,1));adj[v].append((u,w,-1))
    dim=d if symbolic else 1; zero=(0,)*dim;seen={};out=0;components=0
    for v in range(len(adj)):
        if v in seen:continue
        seen[v]=zero;stack=[v];n=0;bad=False;components+=1
        while stack:
            u=stack.pop();n+=1
            for v,w,sgn in adj[u]:
                if symbolic:
                    z=list(seen[u]);z[w]+=sgn;z=tuple(z)
                else:z=(seen[u][0]+sgn*w,)
                if v in seen:
                    if z!=seen[v]:bad=True
                else:seen[v]=z;stack.append(v)
        out+=n-int(not bad)
    return out,components


def isprime(n):
    return n>=2 and all(n%i for i in range(2,isqrt(n)+1))


def primes(p,q):
    L=p*q//gcd(p,q);n=(10000//L+1)*L+1;out=[]
    while len(out)<2:
        if isprime(n):out.append(n)
        n+=L
    return out


def root(n,P):
    divisors=[i for i in range(1,n) if n%i==0]
    for x in range(2,P):
        y=pow(x,(P-1)//n,P)
        if pow(y,n,P)==1 and all(pow(y,i,P)!=1 for i in divisors):return y
    raise AssertionError((n,P))


def literal(kind,m,upper,P):
    d,p,q,H=holes(kind,m,upper);H=set(H)
    assert len(H)==(2*m if kind=='cross' else 2*m-1 if kind=='above' else 2*m+(2 if upper else 3))
    w,z=root(p,P),root(q,P)
    if kind=='below':
        rng=random.Random(20261209+m);a=[rng.randrange(1,10000)%P for _ in range(d)]
    else:a=[2]+[1]*(d-1)
    ybasis=lambda j:[int(i==j) for i in range(p)]
    zbasis=lambda j:[int(i==j) for i in range(q)]
    row=[([a[e]*pow(w,(-e*i)%p,P)%P for e in range(d)],ybasis(i)) for i in range(p)]
    col=[([pow(z,(-e*j)%q,P) for e in range(d)],zbasis(j)) for j in range(q)]
    rad=[([pow(w,i*t,P) for t in range(p)],[pow(z,j*t,P) for t in range(q)]) for i in range(p) for j in range(q) if (i,j) not in H]
    c=(d,p,q,p,q,len(rad));return c,(row,col,rad)


def main():
    checks=0;counts={};fails=[];ind=0
    for kind,ms,uppers in [('cross',range(2,82,2),(False,)),('above',range(2,82),(False,)),('below',range(4,82,2),(False,True))]:
      n=0
      for m in ms:
       for upper in uppers:
        d,p,q,H=holes(kind,m,upper);assert len(set(H))==len(H)
        g,comps=graph_rank(d,p,q,H,kind=='below')
        assert g==min(d*len(H),2*p*q),(kind,m,upper,g)
        n+=1
        if m<=10 and d*p*q<=900:
            for P in primes(p,q):
                c,fs=literal(kind,m,upper,P);got=rank(matrix(c,fs,P),P);want=d*(p*q-len(H))+g;checks+=1
                if got!=want:fails.append((kind,m,upper,P,got,want))
                if m<=4:
                    assert independent(c,fs,P)==got;ind+=1
      counts[kind]=n
    # Deterministic coordinate repairs of the three random finite-field shortfalls.
    for c in [(2,4,6,4,6,0),(2,5,6,5,6,0),(8,1,7,1,7,5)]:
        d,p,q,k,l,s=c;basis=lambda n,i:[int(j==i) for j in range(n)]
        if d==2:fs=([(basis(d,0),basis(p,i)) for i in range(p)],[(basis(d,1),basis(q,j)) for j in range(q)],[])
        else:fs=([(basis(d,0),[1])],[(basis(d,j+1),basis(q,5+j%2)) for j in range(q)],[([1],basis(q,j)) for j in range(s)])
        for P in (1009,1013):
            got=rank(matrix(c,fs,P),P);assert got==expected(*c);checks+=1
    print(json.dumps({'symbolic_graph_cases':counts,'literal_and_repair_checks':checks,'independent_literal_checks':ind,'initial_fourier_failures':fails},sort_keys=True))
if __name__=='__main__':main()
