from random import Random
from itertools import combinations
from collections import Counter

def data(a,c,m,T):
    b=len(m); r=sum(m); q=[a-i for i in m]; s=[c-i for i in m]
    p=[sum(m[g] for g in range(b) if j in T[g]) for j in range(b)]
    x=[max(0,sum(q[j]-1 for j in T[g])-m[g]+1) if m[g] else 0 for g in range(b)]
    H=[r-m[j]-p[j]-q[j]*(s[j]-p[j]) for j in range(b)]
    return q,s,p,x,H

def menus(a,c,m,T):
    q,s,p,x,H=data(a,c,m,T);b=len(m)
    if any(p[j]>s[j] or H[j]<0 for j in range(b)): return None
    out={}
    for g in range(b):
        if not x[g]:continue
        candidates=[j for j in T[g] if H[j]>=m[g]]
        opts=[]
        for size in range(1,len(candidates)+1):
            for R in combinations(candidates,size):
                ell=next((l for l in range(1,x[g]+1) if sum(min(l,q[j]-1) for j in R)>=x[g]),None)
                if ell is None or any(H[j]<m[g]*ell for j in R):continue
                pool=[i for i in range(b) if i!=g and i not in T[g] and all(j not in T[i] for j in R)]
                if sum(m[i] for i in pool)<m[g]*ell:continue
                opts.append((R,ell))
        if not opts:return None
        out[g]=opts
    return out

def solve(a,c,m,T):
    opts=menus(a,c,m,T)
    if opts is None:return None
    order=sorted(opts,key=lambda g:len(opts[g]))
    def go(i,used,sol):
        if i==len(order):return sol.copy()
        g=order[i]
        for R,l in opts[g]:
            if not used.intersection(R):
                sol[g]=(R,l);v=go(i+1,used.union(R),sol)
                if v is not None:return v
                del sol[g]
        return None
    return go(0,set(),{})

def whole_capacity_possible(a,c,m,T):
    q,s,p,x,H=data(a,c,m,T)
    order=sorted([g for g in range(len(m)) if x[g]],key=lambda g:-m[g]*x[g])
    def go(i):
        if i==len(order):return True
        g=order[i];w=m[g]*x[g]
        for j in T[g]:
            if H[j]>=w:
                H[j]-=w
                if go(i+1):return True
                H[j]+=w
        return False
    return go(0)

def search():
    rng=Random(61207);count=Counter();found=[]
    formats=[]
    for a in range(5,15):
      for b in range(a,min(20,2*a+1)):
       for c in range(b,min(70,(a-1)*(b-1))+1):
        r=(a*b*c+a+b+c-3)//(a+b+c-2)
        if r%b and r//b>=2 and a-r//b>=3:formats.append((a,b,c,r))
    rng.shuffle(formats)
    for a,b,c,r in formats[:1600]:
        m=[r//b+int(i<r%b) for i in range(b)];q=[a-i for i in m];s=[c-i for i in m]
        for _ in range(60):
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
                sol=solve(a,c,m,T)
                if sol is not None:
                    rec=(a,b,c,r,m,T,sol,x,H)
                    print('FOUND',repr(rec),flush=True);found.append(rec)
                    break
        if len(found)>=5:break
    print('COUNTS',dict(count),flush=True)
    return found
if __name__=='__main__':search()
