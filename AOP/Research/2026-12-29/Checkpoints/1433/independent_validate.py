"""Independent integer supplied-witness checks, no search, no tensor rank."""
import json
def check(N,up,w):
 if w is None:return
 P=2*N*N;S=3*N-1;G=2*N-1
 r=(P*N+int(up)*(S-1))//S
 # literal population chosen from exact critical identity, not planner state
 t=r//N;delta=P-r-t*G;kap=G-delta;D=r-N*t;Q=N-D
 assert w['r']==r and t>=2 and 0<D<N and 0<delta<G
 def vertical(g,active,permanent,temporary,owners):
  V=N-g
  assert 0<g<N and t+1<=V and active<=V
  assert r<=2*N*V and (t+1)*(N+V)<=2*N*V
  assert temporary<=r-owners and permanent<=temporary
  assert r-temporary>=t+1 and r-permanent>=t
 if 'special' in w:
  assert up and N%9==1
  z=(N-1)//9;assert (t,kap,delta,D,Q)==(6*z,2*z,16*z+1,8*z+1,z)
  s=w['special'];M=s['M'];ks=s['k'];assert 0<M and 2*max(ks)<=t+1 and 2*kap<=t+1
  assert ks and all(0<k<=M for k in ks) and sum(ks)==kap
  g=len(ks);active=16*max(ks)+2*kap
  fp=ft=0
  for k in ks:
   f=2*N-t-26*k;n=2*N-t-1-17*k
   assert k<=f<=n and 2*(N-18*k)-(t+1)>k
   fp+=18*k+f;ft+=18*k+n
  vertical(g,active,fp,ft,9*(t+1)+t)
  forbidden=18*max(ks)*(2*(N-g)-t)
  assert s['Fperm']==fp and s['Ftemp']==ft and s['free']==r-fp-active-t and s['forbidden']==forbidden and r-fp-active-t>forbidden
 else:
  dp=qp=0
  for packet in w['packets']:
   p,q,m,M=[packet[k] for k in ('p','q','repeat','M')]
   assert 1<=p<=8 and 1<=q<=8 and m>0 and M>0
   dp+=p*m;qp+=q*m
   ks,ds=packet['k'],packet['d'];g=len(ks)
   assert len(ds)==g>0 and 2*max(ks)<=t+1
   assert all(0<k<=M and 0<d<=8*M+1 for k,d in zip(ks,ds))
   assert sum(ks)<=kap and sum(ds)<=delta and (sum(ds)==delta if up else sum(ks)==kap)
   fp=ft=0
   for k,d in zip(ks,ds):
    assert (p*k>=q*d if up else p*k<=q*d)
    f=2*N-2*p*k-t-d;n=2*N-(t+1)-(2*p-1)*k
    assert 0<=f<=n and t+1-k<=2*N-2*p*k
    fp+=2*p*k+f;ft+=2*p*k+n
   vertical(g,2*p*max(ks),fp,ft,p*(t+1)+q*t)
   assert packet['Fperm']==fp and packet['Ftemp']==ft
  assert dp<=D and qp<=Q and (qp==Q if up else dp==D)
rows=0;both=0;fail=[]
for line in open('witnesses.jsonl'):
 z=json.loads(line);N=z['N'];assert N==rows+3;rows+=1
 check(N,False,z['lower']);check(N,True,z['upper'])
 if z['lower'] and z['upper']:both+=1
 else:fail.append(N)
assert rows==62 and both==27 and max(fail)==50
print('Independent exact supplied-witness validation: PASS',rows,'rows;',both,'both; last method failure',max(fail))
