import sys,runpy,collections
g=runpy.run_path(sys.argv[1]);status=collections.Counter(); fails=[]
for row in open(sys.argv[2]):
 a,b,_,v=row.rstrip().split('\t');a,b,v=map(int,(a,b,v));M,K,d,e,X=g['graph'](a,b,3);edges=g['fill'](a,b,3,v)
 A=collections.Counter()
 for h,k,p,_ in edges:A[h,k]+=p
 Q=collections.Counter()
 for (h,k),p in A.items():Q[d[h],k]+=p
 loads=[sum((w+1)*g['ceil'](Q[w,k],e[k]) for w in range(3)) for k in range(a)]
 for h in sorted(range(a),key=lambda h:-d[h]):
  P=d[h]+1; left=M[h]-sum(A[h,k] for k in range(a))
  while left:
   moves=[]
   for k in range(a):
    if k in (h,(h+1)%a):continue
    old=g['ceil'](Q[d[h],k],e[k]); maxadd=(old+(K[k]-loads[k])//P)*e[k]-Q[d[h],k]
    for n in range(min(left,maxadd),0,-1):
      if (A[h,k]+n<P) or (0<left-n<P and not any(A[h,j] for j in range(a) if j!=k)): continue
      extra=P*(g['ceil'](Q[d[h],k]+n,e[k])-old)
      moves.append((extra,-n,k));break
   if not moves:break
   extra,mn,k=min(moves); n=-mn
   left-=n;loads[k]+=extra;A[h,k]+=n;Q[d[h],k]+=n
  if left:break
 if left:status['fail']+=1;fails.append((a,b,h,left))
 else:
  assert all(sum(A[h,k] for k in range(a))==M[h] for h in range(a))
  assert all(loads[k]<=K[k] and sum(w*Q[w,k] for w in range(3))>=X[k] for k in range(a))
  assert all(p==0 or p>=d[h]+1 for (h,k),p in A.items())
  status['ok']+=1
print(status)
print('failures',fails[:25])
