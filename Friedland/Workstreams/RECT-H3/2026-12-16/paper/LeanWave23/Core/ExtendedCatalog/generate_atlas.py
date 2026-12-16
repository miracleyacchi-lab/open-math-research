from pathlib import Path
from functools import lru_cache
parts=[[19,25,37,43],[49,55,61]]
for index,part in enumerate(parts):
 out='''import SteinerCyclic23

namespace RectangularH3.ShortPencil.Steiner

noncomputable section

'''
 for t in part:
  k=(t-1)//6
  s=[]
  for u in range(1,t):
   for v in range(u+1,t):
    take=set(min(x,t-x) for x in [u,v,v-u])
    if len(take)==3:s.append((u,v,sum(1<<(d-1) for d in take)))
  @lru_cache(None)
  def rec(m):
   if not m:return ()
   bit=m&-m
   last=set()
   for u,v,b in s:
    if b not in last and bit&b and (b&m)==b:
     last.add(b)
     r=rec(m^b)
     if r is not None:return ((u,v),)+r
   return None
  p=rec((1<<((t-1)//2))-1)
  assert len(p)==k
  base=[(0,*a) for a in p]
  table={0:(0,0,0,0)}
  for i,tr in enumerate(base):
   for u in tr:
    for v in tr:
     if u!=v:
      d=(v-u)%t
      assert d not in table
      w,=set(tr)-{u,v}
      table[d]=(i,u,v,w)
  assert len(table)==t
  u=','.join('['+','.join(map(str,z))+']' for z in base)
  tab=[str(table[i]).replace(' ','') for i in range(t)]
  ws=',\n    '.join(','.join(tab[j:j+6]) for j in range(0,t,6))
  out+=f'''def base{t} (b : Fin {k}) : List (CyclicPoint {k}) :=
  ![{u}] b

def differences{t} (δ : CyclicPoint {k}) : Fin {k} × CyclicPoint {k} × CyclicPoint {k} × CyclicPoint {k} :=
  ![{ws}] (show Fin {t} from δ)

set_option maxHeartbeats 1800000 in
theorem differences{t}_ok : CyclicVerified {k} base{t} differences{t} := by unfold CyclicVerified; decide +kernel

def design{t} : Design {t} {t*k} :=
  designOfCyclic {k} base{t} differences{t} differences{t}_ok

#print axioms design{t}

'''
 Path('SteinerCyclicAtlas'+str(index+1)+'23.lean').write_text(out+'end\nend RectangularH3.ShortPencil.Steiner\n')
