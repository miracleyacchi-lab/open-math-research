"""Symbolic path/two-overlap allocation, compact replay of check.py's arithmetic layout."""
def layout(s,l,j=0):
    assert s>=3*l>=3 and j>=0
    e=(2*l+4+2*j)*s+l;n=e+s;K=2*s+1
    G=[]
    for i in range(l-1):G.append([[i,i+1],{}])
    for i in range(l):
        deg=(i>0)+(i<l-1)
        for _ in range(3-deg):G.append([[i],{}])
    ordinary=list(range(l,s));overlap=ordinary[:2*l];rest=ordinary[2*l:]
    for i,k in enumerate(rest):G[i%len(G)][0].append(k)
    assert len(G)==2*l+1 and sum(len(C) for C,_ in G)==s
    for C,O in G[l-1:]:O[C[0]]=s-len(C)
    for i in range(l-1):
        Dleft=sum(len(C) for k,(C,_) in enumerate(G) if k!=i and all(v<=i for v in C if v<l))
        C,O=G[i];cap=s-len(C);assert 0<=Dleft<=cap
        O[i]=Dleft;O[i+1]=cap-Dleft
    a=len(rest)//2
    for extra in (rest[:a],rest[a:]):
        G.append([overlap+extra,{k:1 for k in extra}])
    d1=s-len(G[-2][0])-len(G[-2][1]);d2=s-len(G[-1][0])-len(G[-1][1])
    assert d1>=0 and d2>=0 and d1+d2==2*l
    G[-2][1].update({k:1 for k in overlap[:d1]})
    G[-1][1].update({k:1 for k in overlap[d1:]})
    for _ in range(j):G.append([list(range(s)),{}])
    counts=[0]*s;weights=[0]*s
    for C,O in G:
        assert 1<=len(C)<=s and len(set(C))==len(C) and set(O)<=set(C) and sum(O.values())==s-len(C)
        for k in C:counts[k]+=1;weights[k]+=K-2-O.get(k,0)
    D=sum(len(C) for C,_ in G);F=2*D-len(G)
    assert sum(s+len(C) for C,_ in G)==n and weights==[F]*s and min(counts)==2+j
    free=sum(s+1-len(C) for C,_ in G);assert free>=K
    w=e-s-1;assert free-K+F==w and n*K==(s+1)*n+s*w+s*K
    for h in range(j+3):
        b=2*e-1-h
        assert divmod(3*e*b-n*(e+b+1),e)==(3*w-2*h,s*h)
    return e,G
if __name__=='__main__':
    count=0
    for s in range(3,81):
        for l in range(1,s//3+1):
            for j in (0,1,4):
                layout(s,l,j);count+=1
    print('integer layouts',count)
