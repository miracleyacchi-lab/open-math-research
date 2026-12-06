from random import Random
from collections import Counter
import networkx as nx
from star_search import data,whole_capacity_possible,solve

def components(flow):
    G=nx.Graph()
    for (g,j),v in flow.items():
        if v:G.add_edge(('g',g),('j',j))
    return [(sorted(i for k,i in C if k=='g'),sorted(i for k,i in C if k=='j')) for C in nx.connected_components(G)]

def certify(a,c,m,T,flow):
    q,s,p,x,H=data(a,c,m,T); b=len(m)
    if any(H[j]<0 or p[j]>s[j] for j in range(b)):return None
    if any(sum(flow.get((g,j),0) for j in T[g])!=m[g]*x[g] for g in range(b)):return None
    if any(sum(flow.get((g,j),0) for g in range(b))>H[j] for j in range(b)):return None
    if any(not(0<=v<=m[g]*(q[j]-1)) or j not in T[g] for (g,j),v in flow.items()):return None
    out=[]
    for G,R in components(flow):
        N={j:sum(flow.get((g,j),0) for g in G) for j in R}; total=sum(N.values())
        if any(H[k]<total-sum(min(N[j],(q[k]-1)*m[j]) for j in R if j!=k and k not in T[j]) for k in R):return None
        eligible=[i for i in range(b) if i not in R and all(j not in T[i] for j in R)]
        if sum(m[i] for i in eligible)<total:return None
        F=nx.DiGraph()
        for g in G:
            F.add_edge('s',('g',g),capacity=m[g]*x[g])
            for i in eligible:
                if i!=g and i not in T[g]:F.add_edge(('g',g),('pool',i),capacity=m[i])
        for i in eligible:F.add_edge(('pool',i),'t',capacity=m[i])
        value,f=nx.maximum_flow(F,'s','t')
        if value!=total:return None
        out.append((G,R,N,{(g,i):f[('g',g)].get(('pool',i),0) for g in G for i in eligible if f[('g',g)].get(('pool',i),0)}))
    return out

def getflow(m,T,q,x,H,rng):
    F=nx.DiGraph(); order=list(range(len(m)));rng.shuffle(order)
    for g in order:
        if not x[g]:continue
        F.add_edge('s',('g',g),capacity=m[g]*x[g],weight=0)
        js=list(T[g]);rng.shuffle(js)
        for j in js:
            if H[j]>0:F.add_edge(('g',g),('j',j),capacity=m[g]*(q[j]-1),weight=rng.randrange(20))
    for j in order:
        if H[j]>0:F.add_edge(('j',j),'t',capacity=H[j],weight=0)
    if 's' not in F or 't' not in F:return None
    f=nx.max_flow_min_cost(F,'s','t')
    if sum(f['s'].values())!=sum(mg*xg for mg,xg in zip(m,x)):return None
    return {(g,j):f[('g',g)].get(('j',j),0) for g in order if x[g] for j in T[g] if f[('g',g)].get(('j',j),0)}

def search():
    rng=Random(202612070445);counter=Counter();found=[]
    formats=[]
    for a in range(5,16):
      for b in range(a, min(25,2*a+5)):
       for c in range(b,min(90,(a-1)*(b-1))+1):
        r=(a*b*c+a+b+c-3)//(a+b+c-2)
        if r%b and r//b>=2 and a-r//b>=3:formats.append((a,b,c,r))
    rng.shuffle(formats)
    for a,b,c,r in formats[:1000]:
        m=[r//b+int(i<r%b) for i in range(b)];q=[a-i for i in m];s=[c-i for i in m]
        for _ in range(60):
            T=[[] for i in range(b)];p=[0]*b; order=list(range(b));rng.shuffle(order)
            for g in order:
                L=0;choice=[j for j in range(b) if j!=g]
                while L<m[g]-1 and choice:
                    j=max(choice,key=lambda j: (q[j]*s[j]-r+m[j]-(q[j]-1)*p[j])/(q[j]-1)+rng.uniform(-2*m[g],2*m[g]))
                    choice.remove(j)
                    if p[j]+m[g]>s[j]:continue
                    T[g].append(j);p[j]+=m[g];L+=q[j]-1
                if L<m[g]-1:break
            else:
                counter['layouts']+=1
                q,s,p,x,H=data(a,c,m,T)
                if min(H)<0 or not any(x):continue
                counter['valid']+=1
                if whole_capacity_possible(a,c,m,T):continue
                counter['whole_impossible']+=1
                for _ in range(3):
                    f=getflow(m,T,q,x,H,rng)
                    if f is None:break
                    comps=components(f)
                    if not any(len(G)>1 and len(R)>1 for G,R in comps):continue
                    counter['many_many_flow']+=1
                    proof=certify(a,c,m,T,f)
                    if proof is None:continue
                    if solve(a,c,m,T) is not None:continue
                    rec=(a,b,c,r,m,T,f,proof,x,H)
                    print('FOUND',repr(rec),flush=True);found.append(rec);break
                else:continue
                if found and found[-1][:4]==(a,b,c,r):break
        if len(found)>=3:break
    print('COUNTS',dict(counter),flush=True)
if __name__=='__main__':search()
