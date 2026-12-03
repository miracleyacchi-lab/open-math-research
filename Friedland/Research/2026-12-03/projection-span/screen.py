from collections import Counter
from itertools import combinations_with_replacement

def conditions(a,b,r,m,ns):
    ds=[(a-n)*(b-n)-(r-n) for n in ns]; K=sum(ds);N=m+sum(ns)
    if min(ds)<=0 or m<2 or K>m*(m-1) or r<N or any(a-n<m for n in ns):return (False,)*4
    A=b>=N and all(K-d<=n for n,d in zip(ns,ds))
    B=a>=N+1 and b>=N+K+1 and all(K-d<=2*n for n,d in zip(ns,ds))
    C=a>=4 and b>=N and K<=b-m and all(d<=b-m-n for d,n in zip(ds,ns))
    return A,B,C,C and any(K-d>2*n for d,n in zip(ds,ns))

def scan():
    counts=Counter(); examples={}; total=0; outside=[]
    for a in range(3,21):
      for b in range(a,41):
        for c in range(b,(a-1)*(b-1)+1):
          if a==3 and b==c and b%2:continue
          r=(a*b*c+a+b+c-3)//(a+b+c-2); total+=1
          m,t=divmod(r,c);counts0=Counter({m:c-t,m+1:t});sizes=[n for n,v in counts0.items() if v>0]
          fs=[False]*4; w=[None]*4
          for source in sizes:
            for ns in combinations_with_replacement(sizes,2):
              used=Counter((source,*ns))
              if any(used[n]>counts0[n] for n in used):continue
              cs=conditions(a,b,r,source,ns)
              for i,z in enumerate(cs):
                if z:fs[i]=True;w[i]=(source,ns,[(a-n)*(b-n)-(r-n) for n in ns])
          f=tuple(fs);counts[f]+=1
          if f not in examples:examples[f]=(a,b,c,r,w)
          if fs[3]:outside.append((a,b,c,r,w[3]))
    print('TOTAL',total)
    for f,n in sorted(counts.items()): print(f,n,examples[f])
    print('prior_union',sum(n for f,n in counts.items() if f[0] or f[1]))
    print('new',sum(n for f,n in counts.items() if f[2]))
    print('new_union',sum(n for f,n in counts.items() if any(f[:3])))
    print('outside_dominance_dimension',len(outside),'examples',outside[:12])
    print('Counts are local applicability only, not full tensor witnesses.')
if __name__=='__main__':scan()
