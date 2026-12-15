"""Exact arithmetic and finite graph checks for GRAPH_EXTENSION.md, not a Lean proof."""
from math import gcd
from random import Random
from collections import Counter
rng=Random(202612150947)
def layout(h,K,s):
    f=h//2; d=h%2; D=K-h; L=2*K-2+s; F=D*L//h
    assert 1<=D<h
    if D<=f:
        g=K-f
        w=g; ext=[]
        if F>g:
            t=max(f+d,F-g)
            assert f+d<=t<g
            w+=t;ext=[t]
        assert D<=F<4*D and F<=w<=F+f+d and D*(f-2)>=F
    else:
        g=K-2*f
        w=2*(f+g); ext=[]
        for _ in range(2):
            if w>=F: break
            t=min(g-1,max(f+d,F-w))
            assert f+d<=t<g
            ext.append(t);w+=t
        assert 3*D<=F<=2*f+4*g-2 and F<=w<=F+2*f and (f+1)*(f-1)>=L
    b=L+F-w
    assert K+1<=b<=L
    return f,d,D,L,F,g,w,ext,b
def graph(h,K,s):
    f,d,D,L,F,g,w,ext,b=layout(h,K,s)
    r=s//2;c=s-r
    I=list(range(g));J=list(range(g,g+f));M=list(range(g+f,K))
    E={(i,j) for i in range(K+r) for j in range(K+c) if i!=j and min(i,j)<K}
    def extra(i):return [K+i] if d else []
    W=0
    def rectangle(rows,cols):
        nonlocal W
        assert not set(rows).intersection(cols)
        assert min(len(rows),len(cols))==f+d
        assert sum(i<K for i in rows+cols)==max(len(rows),len(cols))+f
        W+=max(len(rows),len(cols))
        for i in rows:
            for j in cols:E.remove((i,j))
    if D<=f:
        rectangle(I,J+extra(0))
        if ext:rectangle(J+extra(0),I[:ext[0]])
    else:
        rectangle(I+J,M+extra(0));rectangle(I+M,J+extra(1))
        for k,t in enumerate(ext):rectangle([J,M][k]+extra(k),I[:t])
    assert W==w
    deg=Counter();adj=[[] for _ in range(2*K+s)]
    for i,j in E:
        if i<K:deg[i]+=1
        if j<K:deg[j]+=1
        adj[i].append(K+r+j);adj[K+r+j].append(i)
    assert sum(deg.values())==K*L-h*w>=h*b
    assert max(deg.values())<=b
    seen={0};todo=[0]
    while todo:
        for j in adj[todo.pop()]:
            if j not in seen:seen.add(j);todo.append(j)
    assert len(seen)==len(adj)
    # Columns within each group supply separate slots even after excluding one row.
    groups=[I,J]+([M] if M else [])
    for group in groups:
        for j in group:
            assert all((i,j) in E for i in group if i!=j)
    if D<=f:assert min(deg.values())+D*(f-2)>=b
    else:assert (D+1)*(f-1)>=b
c=Counter();n=0
for h in range(22,129):
    for K in range(h+1,2*h):
        small=K-h<=h//2
        s0=(2 if small else 4)*(h%2)
        for s in range(s0,s0+h//gcd(h,K)):
            ext=layout(h,K,s)[7]
            n+=1
            if h<=25 or (h<=65 and rng.randrange(700)==0):
                graph(h,K,s)
                c[h%2,small,len(ext)]+=1
print('exact layouts:',n,'graph checks:',sum(c.values()))
print('counts (parity,low,number_optional_rectangles):',sorted(c.items()))
