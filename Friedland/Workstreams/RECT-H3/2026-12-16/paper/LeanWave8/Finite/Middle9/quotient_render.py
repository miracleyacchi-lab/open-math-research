#!/usr/bin/env python3
from pathlib import Path
import sys,json
from search import pivots
from fast_render import tree

def inverse(cols,n):
  piv=pivots(cols)
  assert len(piv)==n
  out=[0]*len(cols)
  for j in range(n):
    u=1<<j;p=0
    while u:
      v,w=piv[u.bit_length()-1];u^=v;p^=w
    while p:
      q=p&-p;p^=q;out[q.bit_length()-1]|=1<<j
  return out

def generate(a,b,c,reduced=False):
  pts=json.loads(Path(f'wit-{a}-{b}-{c}.json').read_text())
  r=len(pts);n=a*b;e=n-r
  W=[sum(y<<(i*b) for i in range(a) if x>>i&1) for x,y,z in pts]
  B=pivots(W)
  assert len(B)==r
  missing=[j for j in range(n) if j not in B]
  V=[1<<j for j in missing]
  G=inverse(W+V,n)
  K=G[r:]
  Y=[sum((v>>i&1)<<q for q,v in enumerate(V)) for i in range(n)]
  U=[sum(z<<(q*c) for q,k in enumerate(K) if (k&(y<<(i*b))).bit_count()%2) for x,y,z in pts for i in range(a)]
  Z=[sum(z<<(q*c) for q,k in enumerate(K) if (k&sum(1<<(i*b+j) for i in range(a) if x>>i&1)).bit_count()%2) for x,y,z in pts for j in range(b)]
  C=inverse(U+Z,e*c)
  X1,Y1,Z1=(sum(pts[t][i]<<(t*s) for t in range(r)) for i,s in enumerate((a,b,c)))
  d=f'Q{a}_{b}_{c}'
  vals=[hex(X1),hex(Y1),hex(Z1)]
  decls=[]
  def split(xs,arm,j=1):
    if len(xs)<=48:
      nm=f'{d}_{arm}{j}'
      decls.append(f'def {nm} : FastBinary.Tree := {tree(xs)}')
      return nm
    return f'.fork ({split(xs[::2],arm,j*2)}) ({split(xs[1::2],arm,j*2+1)})'
  for w,t in zip([G[:r],Y,K,C[:len(U)],C[len(U):]],('old','lift','proj','u','v')):
    vals.append(split(w,t))
  if reduced:
    uc=[sum(((k&(y<<(i*b))).bit_count()%2)<<i for i in range(a)) for k in K for x,y,z in pts]
    vc=[sum(((k&sum(1<<(i*b+j) for i in range(a) if x>>i&1)).bit_count()%2)<<j for j in range(b)) for k in K for x,y,z in pts]
    ut=split(uc,'uc')
    vt=split(vc,'vc')
  s='import PackedQuotient\nnamespace RectangularH3.QuotientBinary\n'+'\n'.join(decls)
  s+='\n\n'+f'def {d} : Data := ⟨'+',\n   '.join(vals)+'⟩\n'
  s+='set_option exponentiation.threshold 8192\nset_option maxRecDepth 16384\nset_option maxHeartbeats 96000000\n'
  s+=f'theorem {d}_old : checkOld {d} {a} {b} {e} {r} = true := by rfl\n'
  if reduced:
    s=s.replace('import PackedQuotient','import PackedReduced')
    s+=f'def {d}_red : Reduced := ⟨{d},{ut},{vt}⟩\n'
    s+=f'theorem {d}_parts : checkParts {d}_red {a} {b} {e} {r} = true := by rfl\n'
    if a*b*c>=3000:
      s=s.replace('import PackedReduced','import ReducedRows')
      for q in range(e):
        s+=f'private theorem {d}_row{q} : checkReducedRow {d}_red {a} {b} {c} {r} {q} = true := by rfl\n'
      asm=f'(D := {d}_red) (a := {a}) (b := {b}) (c := {c}) (r := {r})'
      k=f'reducedRowZero {asm}'
      for q in range(e): k=f'(reducedRowStep {asm} (n := {q}) {k} {d}_row{q})'
      s+=f'theorem {d}_proj : checkReduced {d}_red {a} {b} {c} {e} {r} = true := assembleReduced {asm} {k}\n'
    else:
      s+=f'theorem {d}_proj : checkReduced {d}_red {a} {b} {c} {e} {r} = true := by rfl\n' 
    s+=f'#print axioms {d}_parts\n'
  elif a>=9 and a*b*c>=3000:
    s=s.replace('import PackedQuotient','import QuotRows')
    for q in range(e):
      s+=f'private theorem {d}_row{q} : checkProjRow {d} {a} {b} {c} {r} {q} = true := by rfl\n'
    k='projRowZero'
    for q in range(e): k=f'(projRowStep {k} {d}_row{q})'
    asm=f'(d := {d}) (a := {a}) (b := {b}) (c := {c}) (r := {r})'
    k=f'projRowZero {asm}'
    for q in range(e): k=f'(projRowStep {asm} (n := {q}) {k} {d}_row{q})'
    s+=f'theorem {d}_proj : checkProj {d} {a} {b} {c} {e} {r} = true := assembleProj {asm} {k}\n' 
  else:
    s+=f'theorem {d}_proj : checkProj {d} {a} {b} {c} {e} {r} = true := by rfl\n'
  s+=f'#print axioms {d}_old\n#print axioms {d}_proj\nend RectangularH3.QuotientBinary\n'
  if reduced: d='Red'
  else: d='Quot'
  Path(f'{d}GF2Data{a}_{b}_{c}.lean').write_text(s)
if __name__=='__main__':
  for x in sys.argv[1:]:generate(*map(int,x.strip('R').split('-')),reduced=x.startswith('R'))
