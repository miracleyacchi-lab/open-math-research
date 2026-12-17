"""Only generate the two reserved packets, without allocating any filler."""
import sys
import json
from pathlib import Path
if len(sys.argv) != 2: raise SystemExit('usage: generate.py path/to/endpoint-data.json')
d=Path(sys.argv[1])
c=json.loads(d.read_text())
M,K,d,e,tail,mask=[c[k] for k in ('M','K','d','e','q','masks')]
assert c['a']==25 and c['b']==25 and c['c']==89 and c['r']==407
def color(i,v,u):
 k=M[i]-tail[i]
 if v<k:
  s=min(v,u if u<v else u+1)
 else:
  t=v-k
  z=k+u if u<t else u-t
  s=v if z<k else z
 return (i+2+((mask[i]>>s)&1))%25
def derive(g,i):
 return [sum(color(i,v,u)==g for u in range(d[i])) for v in range(M[i])]
print('namespace CenteredTightReservedRaw\ndef data (g : Nat) : Nat × Nat := (#[',end='')
for g in range(25):
 a,b=(g-2)%25,(g-3)%25
 w,x=derive(g,a),derive(g,b)
 def encode(i,weights,opp):
  rank={v: j for j,v in enumerate(sorted(range(M[i]),key=lambda v:(weights[v],v)))}
  seats=[(M[i]-rank[j] if opp else e[g]-M[i]+rank[j]+1) for j in range(M[i])]
  assert seats == [u+1 for u in c['slots'][g][i]]
  return sum(n<<(7*j) for j,n in enumerate(seats))
 print(f'  ({encode(a,w,False)}, {encode(b,x,True)})'+(',' if g<24 else ''))
print('] : Array (Nat × Nat))[g]!\nend CenteredTightReservedRaw')
