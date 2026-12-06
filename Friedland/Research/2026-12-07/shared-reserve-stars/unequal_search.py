"""Search and exact-check unequal private reserve stars. Heuristic edge proposals only."""
from itertools import combinations,product
from random import Random
from collections import Counter
from star_search import data,whole_capacity_possible,solve

def unequal_options(a,c,m,T):
    q,s,p,x,H=data(a,c,m,T);b=len(m)
    if any(p[j]>s[j] or H[j]<0 for j in range(b)):return None
    opts={}
    for g in range(b):
        if not x[g]:continue
        opts[g]=[]
        candidates=[j for j in T[g] if H[j]>=m[g] and q[j]>=2]
        for ds in product(*(range(1+min(q[j]-1,H[j]//m[g],x[g])) for j in candidates)):
            if sum(ds)!=x[g]:continue
            R=tuple(j for j,d in zip(candidates,ds) if d)
            N={j:m[g]*d for j,d in zip(candidates,ds) if d};total=sum(N.values())
            pool=sum(m[h] for h in range(b) if h!=g and h not in T[g] and all(j not in T[h] for j in R))
            if pool<total:continue
            if any(H[k]<total-sum(min(N[j],(q[k]-1)*m[j]) for j in R if j!=k and k not in T[j]) for k in R):continue
            opts[g].append(tuple((j,N[j]//m[g]) for j in R))
        if not opts[g]:return None
    return opts

def unequal_solve(a,c,m,T):
    opts=unequal_options(a,c,m,T)
    if opts is None:return None
    order=sorted(opts,key=lambda g:len(opts[g]))
    def go(i,used,sol):
        if i==len(order):return sol.copy()
        g=order[i]
        for R in opts[g]:
            js={j for j,d in R}
            if js&used:continue
            sol[g]=R;v=go(i+1,used|js,sol)
            if v is not None:return v
            del sol[g]
        return None
    return go(0,set(),{})

def search(perfect_only=False,max_formats=2500,trials=100):
    rng=Random(6120711+perfect_only);count=Counter();found=[];formats=[]
    for a in range(5,19):
      for b in range(a,min(33,3*a+1)):
       for c in range(b,min(150,(a-1)*(b-1))+1):
        S=a+b+c-2;r=(a*b*c+S-1)//S
        if r%b and r//b>=2 and a-r//b>=3 and (not perfect_only or r*S==a*b*c):formats.append((a,b,c,r))
    rng.shuffle(formats);print('FORMAT_POOL',len(formats),'perfect_only',perfect_only,flush=True)
    for a,b,c,r in formats[:max_formats]:
        m=[r//b+int(i<r%b) for i in range(b)];q=[a-i for i in m];s=[c-i for i in m]
        for _ in range(trials):
            T=[[] for i in range(b)]; p=[0]*b
            order=list(range(b));rng.shuffle(order)
            for g in order:
                L=0;choice=[j for j in range(b) if j!=g]
                while L<m[g]-1 and choice:
                    j=max(choice,key=lambda j: (q[j]*s[j]-r+m[j]-(q[j]-1)*p[j])/(q[j]-1)+rng.uniform(-2*m[g],2*m[g]))
                    choice.remove(j)
                    if p[j]+m[g]>s[j]:continue
                    T[g].append(j);p[j]+=m[g];L+=q[j]-1
                if L<m[g]-1:break
            else:
                count['layouts']+=1
                q,s,p,x,H=data(a,c,m,T)
                if min(H)<0 or not any(x):continue
                count['nonnegative_H']+=1
                if whole_capacity_possible(a,c,m,T):continue
                count['whole_impossible']+=1
                if solve(a,c,m,T) is not None:continue
                count['equal_star_impossible']+=1
                sol=unequal_solve(a,c,m,T)
                if sol is not None:
                    rec=(a,b,c,r,m,T,sol,x,H)
                    print('FOUND_UNEQUAL',repr(rec),flush=True);found.append(rec)
                    break
        if len(found)>=3:break
    print('COUNTS',dict(count),flush=True)
    return found
if __name__=='__main__':
    search(True,2500,100)
    search(False,1300,40)
