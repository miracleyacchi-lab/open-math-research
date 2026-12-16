from pathlib import Path as P
import json
def width(x,d,i):
 return (x&((1<<min(i,d))-1)).bit_count()+max(d-i,0)*((x>>i)&1)
def candidate(row):
 a,b,c,o,f,q,s,plan=row
 x,y=(a,b) if o==0 else (b,a);rank=(a*b*c+a+b+c-3)//(a+b+c-2)
 M=[(i+1)*rank//x-i*rank//x for i in range(x)]
 D=[M[i]+M[(i+f)%x]-y for i in range(x)]
 for i,(m,L,R) in enumerate(plan):
  j=(i+q)%x;g=(i+s)%x;p=(g-f)%x;e=c-M[g]-M[p];k=y-M[g]
  X=k*e-rank+M[g]+M[p]
  A=[1+D[j]-width(plan[j][0],D[j],h) for h in range(len(L))]
  B=[1+width(plan[i][0],D[i],h) for h in range(len(R))]
  budget=sum(A+B)-len(A+B)-max(0,X)
  load=[0]*e
  for h,z in enumerate(L):load[z]+=A[h]
  for h,z in enumerate(R):load[z]+=B[h]
  if budget<1 or max(load)>k:continue
  for H,T in [(L,A),(R,B)]:
   pos={u:h for h,u in enumerate(H)}
   for h,u in enumerate(H):
    for v in range(e):
     if u==v:continue
     h2=pos.get(v)
     t=T[h]-(T[h2] if h2 is not None else 0)
     extra=max(0,load[u]-t-k)+max(0,load[v]+t-k)
     if 1<=extra<=budget:
      H[h]=v
      if h2 is not None:H[h2]=u
      print('collision',a,b,c,'receiver',g,'slots',u,v,'old',load[u],load[v],
            'new',load[u]-t,load[v]+t,'loss',extra,'budget',budget)
      return row
 return None
result=None
for f in ['extra-unclipped.jsonl','prior-plans.jsonl']:
 for s in P(f).read_text().splitlines():
  result=candidate(json.loads(s))
  if result: break
 if result:break
if result:P('clipped-example.jsonl').write_text(json.dumps(result)+'\n')
