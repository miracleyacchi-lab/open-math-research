import hashlib,json,sys
from pathlib import Path
b=Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(b).hexdigest()=='ae0ac3b4301b2314344471891956bc5d08fa18719d1b9709a7a462250ba0ec2f'
p=json.loads(b);r=p['receivers'][1]
R=[]
for i,s in enumerate(r['slots']):
 if any(t['combination'] is not None for t in s['tickets']):continue
 m=s['completion']+sum(([t['eval']]+t['pure'] for t in s['tickets']),[])
 e=s['completion']+sum(([t['eval']]*(1+len(t['pure'])) for t in s['tickets']),[])
 assert len(set(m))==len(e)==26 and all(0<=j<593 and not 39<=j<79 for j in m)
 R.append((i,m,e))
assert len(R)==28
with open(sys.argv[2],'w') as f:
 def w(s):print(s,file=f)
 w('import SplitUnitSeat162\nimport Mathlib.Tactic.FinCases\nnamespace RectangularH3.SmallWide.Split168')
 w('def r1Slots : Fin 28 → Fin 39 := !['+','.join(str(r[0]) for r in R)+']')
 for j,k in [(1,'r1Middle'),(2,'r1Third')]:
  w(f'def {k} (s : Fin 28) : List ℕ := match s.val with')
  for i,r in enumerate(R): w(f'  | {i} => ['+','.join(map(str,r[j]))+']')
  w('  | _ => []')
 w('end RectangularH3.SmallWide.Split168')
