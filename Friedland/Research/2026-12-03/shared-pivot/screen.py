from collections import Counter
from itertools import combinations_with_replacement

def possible(a,b,c,r):
    m,t=divmod(r,c)
    counts=Counter({m:c-t,m+1:t})
    sizes=[n for n,v in counts.items() if v>0]
    found=[False]*3
    witnesses=[None]*3
    for source in sizes:
        if source<2:continue
        for ns in combinations_with_replacement(sizes,2):
            used=Counter((source,*ns))
            if any(used[n]>counts[n] for n in used):continue
            ds=[(a-n)*(b-n)-(r-n) for n in ns]
            K=sum(ds);N=sum(ns)+source
            if min(ds)<=0 or K>source*(source-1) or r<N or any(a-n<source for n in ns):continue
            base=all(K-d<=n for n,d in zip(ns,ds))
            cases=[base and b>=N+2*max(ds),base and b>=N,a>=N+1 and b>=N+K+1 and all(K-d<=2*n for n,d in zip(ns,ds))]
            for i,ok in enumerate(cases):
                if ok:found[i]=True;witnesses[i]=(source,ns,ds,N)
    return tuple(found),witnesses

if __name__=='__main__':
    counts=Counter();examples={};total=0
    for a in range(3,21):
      for b in range(a,41):
        for c in range(b,(a-1)*(b-1)+1):
          if a==3 and b==c and b%2:continue
          r=(a*b*c+a+b+c-3)//(a+b+c-2); total+=1
          f,w=possible(a,b,c,r);counts[f]+=1
          if f not in examples:examples[f]=(a,b,c,r,w)
    print('formats excluding known odd-square exceptions',total)
    for f,v in sorted(counts.items()):print(f,v,examples[f])
    print('old aux condition (at least one pair)',sum(v for f,v in counts.items() if f[0]))
    print('new reuse (at least one pair)',sum(v for f,v in counts.items() if f[1]))
    print('two-axis (at least one pair)',sum(v for f,v in counts.items() if f[2]))
    print('reuse new beyond old',sum(v for f,v in counts.items() if f[1] and not f[0]))
    print('two-axis new beyond reuse',sum(v for f,v in counts.items() if f[2] and not f[1]))
    print('These are local applicability counts, not full-rank certificates.')
