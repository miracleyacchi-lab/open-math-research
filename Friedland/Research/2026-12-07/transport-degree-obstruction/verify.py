from fractions import Fraction as Q
from itertools import permutations
from random import Random
from collections import Counter
import networkx as nx

def aggregate(a,c,m,r):
    sizes=sorted(set(m)); ns=[m.count(v) for v in sizes]
    B=[n*v*(v-1) for n,v in zip(ns,sizes)]
    D=[n*((a-v)*(c-v)-r+v) for n,v in zip(ns,sizes)]
    U=[[n*(k-(i==j))*v*(a-w-1) for j,(k,w) in enumerate(zip(ns,sizes))] for i,(n,v) in enumerate(zip(ns,sizes))]
    return sizes,ns,B,D,U

def maxflow(B,D,U):
    if min(D)<0 or sum(B)!=sum(D) or min(min(row) for row in U)<0:return False
    G=nx.DiGraph();G.add_node('s');G.add_node('t')
    for i,v in enumerate(B):G.add_edge('s',('r',i),capacity=v)
    for j,v in enumerate(D):G.add_edge(('c',j),'t',capacity=v)
    for i,row in enumerate(U):
        for j,v in enumerate(row):
            if v>0:G.add_edge(('r',i),('c',j),capacity=v)
    return nx.maximum_flow_value(G,'s','t')==sum(B)

def interval(B,D,U):
    if min(D)<0 or sum(B)!=sum(D) or min(min(row) for row in U)<0:return False
    if len(B)==1:return B[0]<=U[0][0]
    assert len(B)==2
    l=max(0,B[0]-U[0][0],B[0]-D[0],D[1]-U[1][1]); h=min(U[0][1],B[0],B[0]-D[0]+U[1][0],D[1])
    return l<=h

def feasible(a,b,c,r):
    m=[r//b+int(i<r%b) for i in range(b)]
    if max(m)>=a or max(m)>c:return False
    _,_,B,D,U=aggregate(a,c,m,r)
    return interval(B,D,U)

def column_knapsack(a,b,c,r):
    m,h=divmod(r,b);ns=[b-h,h];ms=[m,m+1]
    for j,n in enumerate(ns):
        if not n:continue
        v=ms[j];q=a-v;s=c-v;D=q*s-r+v
        if q<1 or s<0 or D<0:return False
        caps=[t*min(t-1,q-1) for t in ms];Ns=[ns[i]-(i==j) for i in range(2)]
        if m==0:return False # never reached in tested ordered critical formats or permutations with r>=c
        best=max(l*caps[0]+min(Ns[1],(s-l*m)//(m+1))*caps[1] for l in range(min(Ns[0],s//m)+1))
        if best<D:return False
    return True

R=Random(701207); count=0
# General exact compression with arbitrary integer capacities that depend only on types,
# arbitrary supplies/demands constant on types, with a forbidden diagonal.
for _ in range(1200):
    b=R.randrange(2,13); types=[R.randrange(1,5) for _ in range(b)]; ts=sorted(set(types)); ti=[ts.index(v) for v in types]; n=[ti.count(i) for i in range(len(ts))];t=len(n)
    cap=[[R.randrange(8) for j in range(t)] for i in range(t)]
    B0=[R.randrange(15) for i in range(t)]; D0=[R.randrange(15) for j in range(t)]
    if R.randrange(2):D0=B0[:]
    B=[n[i]*B0[i] for i in range(t)];D=[n[i]*D0[i] for i in range(t)]
    U=[[n[i]*(n[j]-(i==j))*cap[i][j] for j in range(t)] for i in range(t)]
    plain=maxflow([B0[i] for i in ti],[D0[j] for j in ti],[[cap[i][j] if g!=h else 0 for h,j in enumerate(ti)] for g,i in enumerate(ti)])
    compressed=maxflow(B,D,U)
    assert plain==compressed
    if t<=2:assert interval(B,D,U)==compressed
    count+=1
print('exact type aggregation cross-check:',count,flush=True)

N=0;bad_relax=0;bad_column=0;bad_both=0;small_bad=0;example=None
for a in range(5,26):
    for b in range(a,75):
        S=a+b-2
        for d in range(S+1,a*b):
            r=a*b-d
            if r*S%d:continue
            c=r*S//d
            if not b<=c<=(a-1)*(b-1):continue
            N+=1; perms=set(permutations((a,b,c)))
            f=any(feasible(*p,r) for p in perms); k=any(column_knapsack(*p,r) for p in perms)
            bad_relax+=not f;bad_column+=not k;bad_both+=f and not k;small_bad+=not feasible(b,a,c,r)
            if f and not k and example is None:example=(a,b,c,r)
print('perfect formats:',N,'all-axis relaxed failures:',bad_relax,'smallest-axis grouping relaxed failures:',small_bad,'all-axis balanced column-knapsack failures:',bad_column,'relax feasible but column infeasible:',bad_both,'first:',example,flush=True)

# Infinite obstruction arithmetic, independently sampled from exact rational q.
# Check only compatible integral b,c,r and the stated critical and large-b hypotheses.
counts=Counter()
for p in range(5,24):
  for den in range(2,10):
    for num in range(den+1,(p-1)*den):
      q=Q(num,den);mu=p*q/(q+1);nu=p-mu;alpha=mu/p;k=q.numerator//q.denominator
      if q.denominator==1 or mu.denominator==1:continue
      for b in [p+500,p+1000,p+2000,p+4000,p+8000]+[p+500+i for i in range(60)]:
        c=q*(b+p-2);r=mu*b
        if c.denominator!=1 or r.denominator!=1:continue
        c=int(c);r=int(r)
        if not b<=c<=(p-1)*(b-1):continue
        m0=(mu.numerator+mu.denominator-1)//mu.denominator
        m1=(nu.numerator+nu.denominator-1)//nu.denominator
        if (p-m0)*(c-m0)-r+m0>=0 or Q(r,c)<=m1-1:continue
        threshold=max(Q(c,k+2),Q(b,2))
        if threshold>=Q(r,p):continue
        assert r*(p+b+c-2)==p*b*c and r>c
        assert (p-m1)*(b-m1)-r+m1<0
        assert (k+1)*r>k*p*(b-1)+p
        assert r>p
        counts['family_instances']+=1
        counts['q_types']+=1
print('general obstruction arithmetic checks:',counts['family_instances'],flush=True)

# Direct uniform relaxed witness for the known solved test family; support count fails.
for t in range(4,1004):
    a,b,c,r=3*t,5,6*t+6,10*t;m=2*t; cap=m*(t-1)
    C=[[0]*b for _ in range(b)]
    for i in range(b):
        C[i][(i+1)%b]=cap;C[i][(i+2)%b]=cap;C[i][(i+3)%b]=2*t
    B=m*(m-1);D=(a-m)*(c-m)-r+m
    assert B==D and all(sum(row)==B for row in C) and all(sum(row[j] for row in C)==D for j in range(b))
    assert max(max(row) for row in C)<=cap and all(C[i][i]==0 for i in range(b))
    assert 3*m>c-m and 2*cap<D
print('explicit relaxed witnesses / support failures: 1000',flush=True)
