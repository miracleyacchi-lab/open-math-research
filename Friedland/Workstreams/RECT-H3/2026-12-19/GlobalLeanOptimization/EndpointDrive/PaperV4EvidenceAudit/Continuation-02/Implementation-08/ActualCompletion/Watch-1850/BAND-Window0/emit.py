import hashlib,json
from pathlib import Path
root=Path(__file__).resolve().parent
raw=(root.parent/'h3-next-physical/BAND/pilot-exact-nullspaces.json').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='61a51877c3c5044b113afab1ef8a128b47b6307c4690d810121f040d34015a32'
events=json.loads(raw)['events']
e=next(a for a in events if a['stage']=='window' and a['label']==0)
assert (e['m'],e['n'],e['pivot'],e['free'])==(24,30,list(range(24)),list(range(24,30)))
def fl(M):return [x for row in M for x in row]
def arr(v):return '#['+','.join(map(str,v))+']'
ns='RectangularH3.LowDeficit.BAND'
dst=root/'src'
text='import BandExactNullspaceRows\nimport Mathlib.Tactic.NormNum.Prime\nimport Mathlib.Tactic.FinCases\n\n'
text+=f'namespace {ns}\nopen Matrix\n'
for name,M in [('win0A',e['A']),('win0L',e['L']),('win0N',e['N'])]:
 m,n=len(M),len(M[0]); text+=f'private def {name}Words : Array Nat := {arr(fl(M))}\n'
 text+=f'def {name} : Matrix (Fin {m}) (Fin {n}) (ZMod 1009) := fun i j => ({name}Words.getD ({n}*i.val+j.val) 0 : Nat)\n'
text+=f'end {ns}\n'
(dst/'BandWindow0ExactData.lean').write_text(text)
for r in range(24):
 (dst/f'BandWindow0ExactRow{r}.lean').write_text(f'''import BandWindow0ExactData
namespace {ns}
open Matrix
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
theorem win0_An_row{r} (j : Fin 6) : (win0A*win0N) {r} j = 0 := by
  fin_cases j <;> decide +kernel
theorem win0_LA_row{r} (j : Fin 24) :
    (win0L*win0A) {r} (Fin.castLE (by decide) j) =
      (1 : Matrix (Fin 24) (Fin 24) (ZMod 1009)) {r} j := by
  fin_cases j <;> decide +kernel
end {ns}
''')
print('window 0; 24×30; same trace; 24 pivot / 6 free; isolate row batches')
