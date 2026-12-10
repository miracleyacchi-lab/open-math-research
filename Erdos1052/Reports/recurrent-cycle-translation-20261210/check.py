"""Exact CRT cycle certificate for multipliers 2,8,128,512. Python3 only by default.
 --scipy selects independent SCC routine (requires numpy/scipy).
"""
import sys, math
PS=(3,5,7,11,13,19,23,59,67)
HS=(1,3,7,9)
EXPECTED=((2,1,4),(4,2,4),(12,9,13),(90,48,59),(576,213,237),(3834,1574,1668),(34628,4207,4297),(244006,5517,5533),(364122,75,75))

def kosaraju(g):
    n=len(g); rev=[[] for _ in g]
    for i,row in enumerate(g):
        for j,h in row: rev[j].append(i)
    seen=bytearray(n); finish=[]
    for i in range(n):
        if seen[i]:continue
        seen[i]=1; st=[(i,0)]
        while st:
            v,k=st[-1]
            if k==len(g[v]):finish.append(v);st.pop();continue
            st[-1]=(v,k+1);w=g[v][k][0]
            if not seen[w]:seen[w]=1;st.append((w,0))
    comp=[-1]*n; nr=0
    for i in reversed(finish):
        if comp[i]>=0:continue
        comp[i]=nr;st=[i]
        while st:
            for w in rev[st.pop()]:
                if comp[w]<0:comp[w]=nr;st.append(w)
        nr+=1
    return comp

def scipy_components(g):
    import numpy as np
    from scipy.sparse import csr_matrix
    from scipy.sparse.csgraph import connected_components
    # independent sparse SCC implementation; labels need not agree
    cols=[j for row in g for j,h in row];ptr=[0]
    for row in g:ptr.append(ptr[-1]+len(row))
    _,lab=connected_components(csr_matrix((np.ones(len(cols),dtype=np.int8),cols,ptr),shape=(len(g),len(g))),directed=True,connection='strong')
    return lab.tolist()

def prime(q):return q>=2 and all(q%d for d in range(2,math.isqrt(q)+1))
def canonical(w):return min(tuple(w[i:]+w[:i]) for i in range(len(w)))
def main():
    M=1;S=[0];scc=scipy_components if '--scipy' in sys.argv else kosaraju
    for p,expect in zip(PS,EXPECTED):
        assert prime(p) and M%p
        A=[r+k*M for r in S for k in range(p) if (r+k*M)%p];M*=p
        idx={r:i for i,r in enumerate(A)}
        g=[[(idx[v],h) for h in HS if (v:=((1<<h)*r-1)%M) in idx] for r in A]
        comp=scc(g)
        good={comp[i] for i,row in enumerate(g) for j,h in row if h!=1 and comp[i]==comp[j]}
        S=[r for i,r in enumerate(A) if comp[i] in good]
        edges=sum(comp[i]==comp[j] and comp[i] in good for i,row in enumerate(g) for j,h in row)
        assert (len(A),len(S),edges)==expect
        print(p,M,len(A),len(S),edges)
    words=[]
    for label in good:
        inds=[i for i in range(len(A)) if comp[i]==label]
        nxt={}
        for i in inds:
            pairs=[(j,h) for j,h in g[i] if comp[j]==label]
            assert len(pairs)==1;nxt[i]=pairs[0]
        i0=min(inds);i=i0;word=[];visited=set()
        while i not in visited:
            visited.add(i);i,h=nxt[i];word.append(h)
        assert i==i0 and len(visited)==len(inds)
        words.append(canonical(word))
    assert sorted(map(len,words))==[1,3,3,5,11,19,33]
    costs=[];Q=set(PS)
    for w in sorted(words,key=lambda x:(len(x),x)):
        if all(h==7 for h in w): H=7;C=1;q=127
        else:
            H=sum(w);C=0
            for h in w:C=(1<<h)*C+1
            q={13:8191,109:745988807}[H]
        assert prime(q) and pow(2,H,q)==1 and C%q!=0
        Q.add(q);costs.append(len(w)*(q+1))
        print('cycle',','.join(map(str,w)),'H',H,'q',q,'Cmodq',C%q)
    period=math.lcm(*(q-1 for q in Q));cap=(2*len(Q)+1)*(M+sum(costs))+2*len(Q)
    assert len(Q)==12 and cap==1002792148699 and period==1948977814443660
    print('M',M,'period',period,'strict_cap',cap)
if __name__=='__main__':main()
