import pathlib
def graph(a,b,t):
    L=a+b-2
    c=L+t
    r=(a*b*c+L+c-1)//(L+c)
    M=[(i+1)*r//a-i*r//a for i in range(a)]
    K=[b-m for m in M]
    d=[M[i]+M[(i+1)%a]-b for i in range(a)]
    e=[c-M[g]-M[g-1] for g in range(a)]
    X=[K[g]*e[g]-r+M[g]+M[g-1] for g in range(a)]
    return M,K,d,e,X
out=[]
paired=separated=all_primary=0
for a in range(25,48):
 for b in range(a,4*a):
  L=a+b-2
  for t in range(5,L-5):
   if t*(t+a+3)<=2*(a-7)*L: continue
   E=a*b*L//(2*L+t);u=max(j for j in range(a) if j*(L-j+1)<=E)
   if E<=u*L: continue
   paired+=1
   M,K,d,e,X=graph(a,b,t)
   if all(e[g]>=M[g-2]+M[g-3] and K[g]>max(d[g-2],d[g-3]) for g in range(a)):
    separated+=1
    if not all(X[g]<=M[g-2]*d[g-2] for g in range(a)): continue
    all_primary+=1
    if min(M)!=max(M): continue
    out.append((a,b,L+t,M[0]))
assert len(out)==152
assert (paired,separated,all_primary)==(28335,5655,167)
print(f"paired {paired}, separated {separated}, all-primary scalar candidate {all_primary}, uniform accepted {len(out)}")
source=pathlib.Path('CenteredUniformCatalog.template').read_text()
pathlib.Path('CenteredUniformCatalog.lean').write_text(source.replace('__TABLE__', ',\n '.join(map(str,out))))
