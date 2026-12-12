"""Exact CRT/SCC certificate. No primality assumptions about paths beyond those in PROOF.
Default: independent integer/dict/Kosaraju graph. --scipy: vectorized CRT and SciPy SCC.
The finite calculation only verifies the graphs; the proof of the unbounded path result is separate.
"""
from collections import Counter
from math import prod, lcm, isqrt
import json, sys
PS=(3,5,7,11,13,19,23,59)
QS=PS+(137,8191)
HS_A=(1,3,9,15)
HS_B=(1,9,11)
EXPECTED={HS_A:((1,1,4,1),(3,2,4,2),(10,4,6,1),(36,26,32,2),(286,97,104,3),(1649,682,707,7),(14322,470,471,8),(26790,17,17,2)), HS_B:((1,1,3,1),(3,2,3,2),(10,8,10,3),(72,30,36,4),(330,101,108,5),(1717,686,711,9),(14406,470,471,8),(26790,17,17,2))}
WORDS=((1,1,1,1,9),(1,1,9,9,9,1,1,9,9,9,1,9))
SCREENS=(8191,137)

def prime(q):return q>=2 and all(q%d for d in range(2,isqrt(q)+1))
def order2(p):
    a=2%p;k=1
    while a!=1:a=2*a%p;k+=1
    return k

def kosaraju(g):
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

def build_int(S,M,p,HS):
    D=M*p
    A=sorted(r+M*k for r in S for k in range(p) if (r+M*k)%p not in (0,p-1))
    idx={r:i for i,r in enumerate(A)}
    g=[[(idx[v],h) for h in HS if (v:=(r*2**h-1)%D) in idx] for r in A]
    return A,g,kosaraju(g)

def build_scipy(S,M,p,HS):
    import numpy as np
    from scipy.sparse import csr_matrix
    from scipy.sparse.csgraph import connected_components
    D=M*p
    assert (D-1)*2**max(HS)<2**63
    A=(np.asarray(S,dtype=np.int64)[:,None]+M*np.arange(p,dtype=np.int64)[None,:]).reshape(-1)
    A=np.sort(A[(A%p!=0)&(A%p!=p-1)])
    rows=[];cols=[];hs=[]
    for h in HS:
        v=(A*2**h-1)%D;j=np.searchsorted(A,v);i=np.flatnonzero(j<len(A));j=j[i];v=v[i];mask=A[j]==v;i=i[mask];j=j[mask]
        rows.extend(i.tolist());cols.extend(j.tolist());hs.extend([h]*len(i))
    G=csr_matrix((np.ones(len(rows),dtype=np.int8),(rows,cols)),shape=(len(A),len(A)))
    _,C=connected_components(G,directed=True,connection='strong')
    g=[[] for _ in A]
    for i,j,h in zip(rows,cols,hs):g[i].append((j,h))
    return A.tolist(),g,C.tolist()

def canonical(w):return min(tuple(w[i:]+w[:i]) for i in range(len(w)))

def audit(HS,build):
    S=[0];M=1;records=[]
    for p in PS:
        A,g,C=build(S,M,p,HS);M*=p
        good={C[i] for i,row in enumerate(g) for j,h in row if h!=1 and C[i]==C[j]}
        S=[r for i,r in enumerate(A) if C[i] in good]
        e=sum(C[i] in good and C[i]==C[j] for i,row in enumerate(g) for j,h in row)
        records.append((len(A),len(S),e,len(good)))
    assert tuple(records)==EXPECTED[HS]
    words=[]
    for c in good:
        inds=[i for i in range(len(A)) if C[i]==c];nxt={}
        for i in inds:
            E=[(j,h) for j,h in g[i] if C[j]==c]
            assert len(E)==1;nxt[i]=E[0]
        v=min(inds);start=v;visited=set();w=[]
        while v not in visited:
            visited.add(v);v,h=nxt[v];w.append(h)
        assert v==start and len(w)==len(inds)
        words.append(canonical(w))
    assert tuple(sorted(words))==tuple(sorted(WORDS))
    return {'heights':HS,'stages':records,'cycles':sorted(words)}

def main():
    build=build_scipy if '--scipy' in sys.argv else build_int
    assert len(set(QS))==len(QS) and all(prime(q) for q in QS)
    out={'graphs':[audit(h,build) for h in (HS_A,HS_B)]}
    cycles=[]
    for w,q in zip(WORDS,SCREENS):
        H=sum(w);c=0
        for h in w:c=2**h*c+1
        assert pow(2,H,q)==1 and c%q!=0
        # All rotations, independent direct modular orbit check at each phase.
        for i in range(len(w)):
            C=0
            for h in w[i:]+w[:i]:C=(pow(2,h,q)*C+1)%q
            assert C and len({(-j*C)%q for j in range(q)})==q
        cycles.append({'word':w,'H':H,'prime':q,'C_mod_q':c%q,'strict_per_cycle':sum(h!=1 for h in w)})
    V=prod(q-2 for q in PS);M=prod(PS);D=prod(QS);P=lcm(*(order2(q) for q in QS))
    cap_run=V+sum((q+1)*sum(h!=1 for h in w) for w,q in zip(WORDS,SCREENS))
    cap=(len(QS)+1)*cap_run+2*len(QS)
    assert (M,V,D,P,cap_run,cap)==(387131745,30218265,434426468891415,12689820,30227423,332501673)
    assert all(pow(2,P,q)==1 for q in QS)
    assert len({pow(2,h,D) for h in (1,3,9,11,15)})==5
    out.update({'translations':cycles,'M':M,'states':V,'D':D,'period':P,'cap':cap,'cap_per_run':cap_run})
    print(json.dumps(out,sort_keys=True))
if __name__=='__main__':main()
