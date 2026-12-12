"""Finite certificate for unrestricted mixtures of heights 3 and 7.
Standard-library integer graph, independent of the exploratory NumPy/SciPy SCC.
This checks only the finite graph and translation arithmetic, not the full UPN conjecture.
"""
from collections import Counter
from math import prod, lcm, isqrt
import json
HS=(3,7)
PS=(3,5,7,11,13,19,23,59,31)
EXTRA=(127,8191,3463)
EXPECTED=((1,1,2,1),(3,1,2,1),(5,5,7,2),(45,22,27,3),(242,116,133,3),(1972,892,961,4),(18732,3737,3826,8),(213009,5500,5516,10),(159500,1407,1407,29))

def prime(q):return q>1 and all(q%d for d in range(2,isqrt(q)+1))
def order(p):
    x=2%p;t=1
    while x!=1:x=x*2%p;t+=1
    return t

def scc(g):
    rev=[[] for _ in g]
    for i,row in enumerate(g):
        for j,h in row:rev[j].append(i)
    seen=bytearray(len(g));finish=[]
    for i in range(len(g)):
        if seen[i]:continue
        seen[i]=1;stack=[(i,0)]
        while stack:
            v,k=stack[-1]
            if k==len(g[v]):finish.append(v);stack.pop();continue
            stack[-1]=(v,k+1);w=g[v][k][0]
            if not seen[w]:seen[w]=1;stack.append((w,0))
    C=[-1]*len(g);n=0
    for i in reversed(finish):
        if C[i]>=0:continue
        C[i]=n;stack=[i]
        while stack:
            for w in rev[stack.pop()]:
                if C[w]<0:C[w]=n;stack.append(w)
        n+=1
    return C

def stage(S,M,p):
    D=M*p
    A=sorted(x+M*k for x in S for k in range(p) if (x+M*k)%p not in (0,p-1))
    idx={r:i for i,r in enumerate(A)}
    g=[[(idx[v],h) for h in HS if (v:=((r<<h)-1)%D) in idx] for r in A]
    C=scc(g)
    good={C[i] for i,row in enumerate(g) for j,h in row if C[i]==C[j]}
    retained=[r for i,r in enumerate(A) if C[i] in good]
    e=sum(C[i] in good and C[i]==C[j] for i,row in enumerate(g) for j,h in row)
    return retained,A,g,C,good,(len(A),len(retained),e,len(good))

def primitive(w):
    for d in range(1,len(w)+1):
        if len(w)%d==0 and w[:d]*(len(w)//d)==w:
            a=w[:d];return min(a[i:]+a[:i] for i in range(d))
    raise AssertionError

def main():
    Q=PS+EXTRA;assert len(set(Q))==12 and all(map(prime,Q))
    S=[0];M=1;records=[]
    for p in PS:
        S,A,g,C,good,rec=stage(S,M,p);M*=p;records.append(rec)
    assert tuple(records)==EXPECTED
    words=Counter();lengths=Counter()
    for c in good:
        nodes=[i for i,v in enumerate(C) if v==c]
        nxt={}
        for i in nodes:
            E=[(j,h) for j,h in g[i] if C[j]==c]
            assert len(E)==1;nxt[i]=E[0]
        i=min(nodes);start=i;w=[];vis=set()
        while i not in vis:
            vis.add(i);i,h=nxt[i];w.append(h)
        assert i==start and len(vis)==len(nodes)
        u=primitive(tuple(w));words[u]+=1;lengths[len(w)]+=1
    assert len(words)==3 and sorted((len(w),n) for w,n in words.items())==[(1,24),(3,4),(111,1)]
    trans=[];total=0
    for w,count in sorted(words.items(),key=lambda item:len(item[0])):
        H=sum(w);q={1:127,3:8191,111:3463}[len(w)]
        assert pow(2,H,q)==1
        for i in range(len(w)):
            c=0
            for h in w[i:]+w[:i]:c=((c<<h)+1)%q
            assert c!=0
        c=0
        for h in w:c=((c<<h)+1)%q
        total+=count*(q+1)*len(w)
        trans.append(dict(word=''.join(map(str,w)),count=count,H=H,q=q,intercept_mod_q=c))
    V=prod(p-2 for p in PS);D=prod(Q);P=lcm(*(order(p) for p in Q))
    run=V+total;cap=(len(Q)+1)*run+2*len(Q)
    assert (V,D,P,run,cap)==(876329685,43232825246659193145,3014951940,876815565,11398602369)
    print(json.dumps(dict(stages=records,cycle_lengths=sorted(lengths.items()),primitive_words=trans,states=V,modulus=D,period=P,cap_run=run,cap=cap),sort_keys=True))
if __name__=='__main__':main()
