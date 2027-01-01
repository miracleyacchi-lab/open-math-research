import json,sys,glob
def gauss(A,w):
 h=len(A);R=A+[1<<i for i in range(w)]
 seed=0;free=[]
 for p in reversed(range(w)):
  j=next((j for j in range(h) if R[j]>>p&1),None)
  if j is None:free.append(p);continue
  assert j*w+p<2**32
  seed=(seed<<32)+(j*w+p)
  v=R[j];R=[x^v if x>>p&1 else x for x in R]
 assert not any(R[:h])
 return seed,free,R[h:]

def pk(w,arr):
 v=0
 for x in reversed(list(arr)):
  assert 0<=x<2**w
  v=(v<<w)+x
 return v

def gen(a,b,c,r,k,t,d,E,n,U,P,G,free,label=None):
 xi=[sum(1<<l for l,(x,y) in enumerate(U) if i==x)for i in range(a)]
 yi=[sum(1<<l for l,(x,y) in enumerate(U) if j==y)for j in range(b)]
 X=[sum(xi[i]for i in range(a)if x>>i&1)for x,y in P]
 Y=[sum(yi[j]for j in range(b)if y>>j&1)for x,y in P]
 base=[x&y for x,y in zip(X,Y)]
 seeds=[];addr=[];tiles=[]
 for s in range(t):
  A=base+[z&Y[s]for z in xi]+[z&X[s] for z in yi]
  seed,v,R=gauss(A,n)
  assert len(v)==d, (s,d,len(v))
  seeds.append(seed);addr.append(pk(16,v))
  tiles.append([pk(1,((z>>i)&1 for i in v))<<(s*d) for z in R])
 A=[sum(tiles[s][i] for s in range(t) if G[s]>>g&1 and s>=t*g//k) for g in range(k)for i in range(n)]
 last,v,R=gauss(A,t*d)
 assert not v
 if label is None:label=f'case{a}x{b}x{c}'
 st=f'''import U2G150
namespace RectangularH3.U2Jan.Binary
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 80000000
set_option exponentiation.threshold 32000000

def {label}:Raw where
  a:={a}
  b:={b}
  k:={k}
  T:={t}
  n:={n}
  d:={d}
'''
 for name,w,arr in [('ui',16,[x for x,y in U]),('uj',16,[y for x,y in U]),('X',a,[x for x,y in P]),('Y',b,[y for x,y in P]),('G',k,G),('ind',16*d,addr),('ops',32*(n-d),seeds)]:
  st+=f"  {name}:=fun i=>row {w} i {hex(pk(w,arr))}\n"
 st+=f'''  last:={hex(last)}

theorem {label}_ok:{label}.check=true:=by decide +kernel

#print axioms {label}_ok
end RectangularH3.U2Jan.Binary
'''
 return st

if __name__=='__main__':
 for v in sys.argv[1:]:
  a,b,c=map(int,v.split('_'))
  name=f'U2Bin{a}x{b}x{c}'
  code=gen(**json.load(open(f'rec/gale{v}.json')))
  print(name,len(code))
  open('work/'+name+'.lean','w').write(code)
