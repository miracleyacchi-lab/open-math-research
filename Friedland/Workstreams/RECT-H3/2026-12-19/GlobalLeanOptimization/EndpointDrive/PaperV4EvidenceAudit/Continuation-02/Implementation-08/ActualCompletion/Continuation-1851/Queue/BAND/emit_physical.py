import hashlib,json
from pathlib import Path
d=Path(__file__).resolve().parent
raw=(d.parent/'h3-next-physical/BAND/pilot-exact-nullspaces.json').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='61a51877c3c5044b113afab1ef8a128b47b6307c4690d810121f040d34015a32'
es={(e['stage'],e['label']):e for e in json.loads(raw)['events']}
P=1009; s=1
def draw(p):
 global s
 s=s*48271%2147483647
 return s%p
for i in range(135):
 X=[1]+[draw(P) for _ in range(12)]; Y=[1]+[draw(P) for _ in range(12)]
 if i==95: x,y=X,Y
weights=[1+draw(1008) for _ in range(3)]
assert weights==[673,894,825]
N=es['pairs',0]['N']
K=[es['slice',i]['N'] for i in range(3)]
C=[[sum(y[j]*N[13*i+j][t] for j in range(13))%P for t in range(34)] for i in range(1,13)]
C += [[sum(x[i]*N[13*i+j][t] for i in range(13))%P for t in range(34)] for j in range(1,13)]
assert [[sum(c[t]*weights[j//10]*K[j//10][t][j%10] for t in range(34))%P for j in range(30)] for c in C]==es['window',0]['A']
def arr(x): return '#['+','.join(map(str,x))+']'
dst=d/'src'
out='''import BandWindow0ActualInput
namespace RectangularH3.LowDeficit.BAND
open Matrix
'''
out+=f'def win0Xwords : Array Nat := {arr(x)}\ndef win0Ywords : Array Nat := {arr(y)}\n'
out+=f'def win0Cwords : Array Nat := {arr([v for row in C for v in row])}\n'
for i in range(3): out+=f'private def win0Kwords{i} : Array Nat := {arr([v for row in K[i] for v in row])}\n'
out+='''def win0K (g : Fin 3) : Matrix (Fin 34) (Fin 10) (ZMod 1009) := fun i j =>
  let table := if g.val=0 then win0Kwords0 else if g.val=1 then win0Kwords1 else win0Kwords2
  table.getD (10*i.val+j.val) 0
def win0CArchived : Matrix (Fin 24) (Fin 34) (ZMod 1009) :=
  fun i j => win0Cwords.getD (34*i.val+j.val) 0

def win0XSmall (i : Fin 13) : ZMod 1009 := win0Xwords.getD i.val 0
def win0YSmall (j : Fin 13) : ZMod 1009 := win0Ywords.getD j.val 0
def win0WSmall : Matrix (Fin 34) (Fin 30) (ZMod 1009) := fun i j =>
  (if j.val/10=0 then 673 else if j.val/10=1 then 894 else 825) *
    win0K ⟨j.val/10,by have := j.isLt; omega⟩ i ⟨j.val%10,Nat.mod_lt _ (by decide)⟩
end RectangularH3.LowDeficit.BAND
'''
(dst/'BandWindow0PhysicalData.lean').write_text(out)
print('literal mark=95; X/Y from original stream; compressed 24×34 times 34×30 = archived window0')
