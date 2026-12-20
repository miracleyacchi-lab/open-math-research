import ast,re,sys
from pathlib import Path
p=Path(__file__).parent/'src'
s=(p/'BandWindow0ExactData.lean').read_text()
def a(k):return ast.literal_eval(re.search(r'win0'+k+r'Words : Array Nat := #(\[.*?\])',s).group(1))
A,N=a('A'),a('N')
head='namespace RectangularH3.LowDeficit.BAND\nopen Matrix\nopen scoped BigOperators\n'
for i,j in [(20,0)] if len(sys.argv)==1 else [(i,j) for i in range(20,24) for j in range(6)]:
 names=[]
 vals=[]
 for b in range(6):
  name=f'BandWindow0Row{i}AnChunk{j}{b}'; t=f'win0_row{i}AnChunk{j}{b}';names.append((name,t))
  rem=sum(A[30*i+5*b+k]*N[6*(5*b+k)+j] for k in range(5))%1009
  vals.append(rem)
  f=p/(name+'.lean')
  if not f.exists():f.write_text(f'import BandWindow0ExactData\nimport Mathlib.Logic.Equiv.Fin.Basic\n{head}set_option maxRecDepth 12000\nset_option maxHeartbeats 6000000\ntheorem {t} :\n  (∑ k : Fin 5, win0A {i} (finProdFinEquiv (({b} : Fin 6),k)) *\n    win0N (finProdFinEquiv (({b} : Fin 6),k)) {j}) = {rem} := by\n  decide +kernel\n#print axioms {t}\nend RectangularH3.LowDeficit.BAND\n')
 name=f'BandWindow0Row{i}An'+('Left' if j<3 else 'Right')+f'Scalar{j%3}'
 t=f'win0_row{i}An'+('Left' if j<3 else 'Right')+str(j%3)
 (p/(name+'.lean')).write_text(''.join(f'import {m}\n' for m,_ in names)+head+f'''theorem {t} : (win0A * win0N) {i} ({j} : Fin 6) = 0 := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp (finProdFinEquiv : Fin 6 × Fin 5 ≃ Fin 30),
    Fintype.sum_prod_type]
  let C : Fin 6 → ZMod 1009 := ![{', '.join(map(str,vals))}]
  have hc (b : Fin 6) :
      (∑ k : Fin 5, win0A {i} (finProdFinEquiv (b,k)) *
        win0N (finProdFinEquiv (b,k)) {j}) = C b := by
    fin_cases b
{chr(10).join(f'    · exact {v}' for _,v in names)}
  rw [Finset.sum_congr rfl (fun b _ => hc b)]
  decide +kernel
#print axioms {t}
end RectangularH3.LowDeficit.BAND
''')
