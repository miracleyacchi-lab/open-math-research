# Parent-approved ONE analytically selected format only, exact Nat arithmetic.
# Not a Lean proof, no claim true Box193 membership or new cut.
import json,hashlib
from pathlib import Path
D=Path(__file__).resolve().parent
a,b,c,r,E=18,24,85,294,138
L=a+b-2
sub=lambda x,y:max(0,x-y)
div=lambda x,y: x//y if y else 0
ceil=lambda x,y:div(sub(x+y,1),y)
def vertex(A,B,lo,hi):return max(lo,min(hi,div(sub(A,B),2)))
def charge(l,j,w):return (j+1)*sub(sub(l,w),sub(j,sub(w//2,((j+1)%2)*((w//2)%2))))
def cut(e,c,r,w,B,u,v):
 q=div(r*w,c)
 x=vertex(e+c,B,u,min(q,v))
 y=vertex(e,B,max(u,q+1),v)
 return (u>min(q,v) or (e+c)*x+B*w<1+r*w+x*x+B*x) and (max(u,q+1)>v or e*y+B*w<y*y+B*y)
def branch(l,e,c,r,j,t,w):
 if 2*j<=w:
  P=w*sub(e+l,w)
  return cut(e,c,r,w,(j+1)*sub(l,w),max(w,div(sub(1+r*w,P)+sub(sub(c,l),1),sub(c,l))),min(e,div(P,l),w+t*sub(w,2)))
 return w in (1,2) or cut(e,c,r,w,charge(l,j,w),w,e if w==0 else min(e,w+t*sub(w,2)))
def rowcheck(j,level):
 n=b-1;T=E+j+1;m=a-j-1;d=ceil(T,b)
 q0,qr=divmod(T-d,n);p0,pr=divmod(j*j,n)
 q=[d]+[q0+(i<qr) for i in range(n)]
 p=[0]+[p0+(i<pr) for i in range(n)]
 u=[0];v=[0];conversions=[0]
 for qi,pi in zip(q[1:],p[1:]):
  W=sub(a+(d-1)*qi,pi+1+(d-1)*(j+1))
  vi=max(sub(sub(qi,j),1),ceil(sub(W,m),sub(d,1)),ceil(sub(pi+W+d,a),sub(d,1)))
  ui=sub(W,d*vi)
  e=min(level,div(ui,d),sub(sub(qi,pi),vi))
  u.append(sub(ui,d*e));v.append(vi+e);conversions.append(e)
 rowbad=[i for i in range(b) if u[i]+v[i]>m or (i>0 and (p[i]+v[i]>q[i] or p[i]>j or p[i]+u[i]+v[i]+d>a or p[i]+u[i]+v[i]+1+sub(j+1+v[i],q[i])*sub(d,1)>a))]
 k,rr=divmod(sum(v),m)
 hallbad=[]
 for s in range(m+1):
  X0=s*k+sub(s,m-rr);A=sum(min(ui,sub(s,vi)) for ui,vi in zip(u,v));B=sub(sum(min(ui,s) for ui in u),X0);need=d*sub(j*s,X0)
  if need>max(A,B):hallbad.append([s,need,A,B])
 return dict(d=d,level=level,ok=not rowbad and not hallbad,rowbad=rowbad,hallbad=hallbad,utotal=sum(u),vtotal=sum(v),extra=sum(conversions))
assert r==ceil(a*b*c,L+c) and E==a*b-r
results=[]
for j in range(2,a-1):
 # Exact original numeric gate. All other common conditions true for tuple.
 if not (2*(j+1)-3+j<=L and E+j+2<=r and E<=(j+1)*(L-j)):continue
 ts=[]
 for t in range(j+1):
  if E>(t+1)*(L-t):continue
  first=next((w for w in range(L) if not branch(L,E,c,r,j,t,w)),None)
  ts.append(dict(t=t,scan=first is None,first_false_w=first))
 if not ts:continue
 old=rowcheck(j,0);conv=rowcheck(j,1);sat=rowcheck(j,a)
 results.append(dict(j=j,t_checks=ts,old=old,conv1=conv,convMax=sat))
out=dict(status='planning exact Nat arithmetic one tuple, no actual kernel positive/negative guard proof and no true residual count',tuple=[a,b,c,r,E],L=L,results=results)
out['old_positive_j']=[z['j'] for z in results if z['old']['ok'] and any(t['scan'] for t in z['t_checks'])]
out['new_conversion_positive_j']=[z['j'] for z in results if not z['old']['ok'] and (z['conv1']['ok'] or z['convMax']['ok']) and any(t['scan'] for t in z['t_checks'])]
p=D/'SingleAnalyticConversionPilot2039.json';p.write_text(json.dumps(out,indent=2)+'\n')
for z in results:
 print('j',z['j'],'scan_true_t',[t['t'] for t in z['t_checks'] if t['scan']],'old',z['old']['ok'],'conv1',z['conv1']['ok'],'convMax',z['convMax']['ok'],'old_fail',z['old']['hallbad'][:1])
print('old positive j',out['old_positive_j'],'new conv positive j',out['new_conversion_positive_j'])
print('OUTPUT SHA',hashlib.sha256(p.read_bytes()).hexdigest())
