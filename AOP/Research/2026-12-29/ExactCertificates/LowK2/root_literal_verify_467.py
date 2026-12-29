import json,itertools,sys
p=1009
x=json.load(open(sys.argv[1]))["true_467_floor"]
a,b,c=x["dimensions"]; pts=x["actual_integer_factor_vectors"]
assert len(pts)==x["rank"]==11 and (a,b,c)==(4,6,7)
cols=[]
for u,v,w in pts:
 assert all(any(z!=0 for z in t) for t in [u,v,w])
 for j in range(a): cols.append([int(i==j)*v[k]*w[l]%p for i,k,l in itertools.product(range(a),range(b),range(c))])
 for j in range(b): cols.append([u[i]*int(k==j)*w[l]%p for i,k,l in itertools.product(range(a),range(b),range(c))])
 for j in range(c): cols.append([u[i]*v[k]*int(l==j)%p for i,k,l in itertools.product(range(a),range(b),range(c))])
assert len(cols)==187 and len(cols[0])==168
M=[row[:] for row in cols];r=0
for j in range(168):
 k=next((i for i in range(r,len(M)) if M[i][j]),None)
 if k is None:continue
 M[k],M[r]=M[r],M[k]
 u=pow(M[r][j],-1,p);M[r]=[u*v%p for v in M[r]]
 for i in range(r+1,len(M)):
  z=M[i][j]
  if z:M[i]=[(v-z*w)%p for v,w in zip(M[i],M[r])]
 r+=1
assert r==11*(a+b+c-2)==165
print("PASS independent fixed literal JSON full tangent 187 x 168 GF1009 rank",r)
