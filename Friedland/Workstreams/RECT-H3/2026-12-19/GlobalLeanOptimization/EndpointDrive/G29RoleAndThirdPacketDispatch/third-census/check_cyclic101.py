import sys,runpy,collections
g=runpy.run_path(sys.argv[1]); counts=collections.Counter()
for row in open(sys.argv[2]):
 a,b,_,v=row.rstrip().split('\t');a,b,v=map(int,(a,b,v));M,K,d,e,X=g['graph'](a,b,3);edges=g['fill'](a,b,3,v);Q=collections.Counter()
 for h,k,p,_ in edges:Q[d[h],k]+=p
 assert all(w<=2 for w in d)
 size=all(2*w+1<=e[k] for w in d for k in range(a)); hk=all(sum((w+1)*g['ceil'](q,e[k]) for (w,k2),q in Q.items() if k2==k)<=K[k] for k in range(a));full=min(d)>=0
 counts[size,hk,full]+=1
print(counts)
