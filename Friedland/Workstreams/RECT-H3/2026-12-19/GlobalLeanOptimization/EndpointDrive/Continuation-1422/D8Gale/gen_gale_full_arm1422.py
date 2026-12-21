"""Compose accepted disjoint actual mark375 receipts; no numerical recheck."""
from pathlib import Path
import sys
X=[0,2,6,10,12]; Y=[0,6,12,18,24,30,36,37]
out=Path(sys.argv[1]); lines=[]
for tag,b in [('X',X),('Y',Y)]:
 for a,c in zip(b,b[1:]): lines.append(f'import D8GaleArm{tag}375{a}to{c}1422')
lines+=['','namespace RectangularH3.Case3aD8Gale','open scoped BigOperators','set_option maxRecDepth 8000','']
for tag,b,lim,ax,var,ij in [('X',X,12,13,'y','(b.succ,j)'),('Y',Y,37,38,'x','(j,b.succ)')]:
 name=f'mark375{tag}Data1422'
 lines += [f'def {name} (i : Fin {lim}) (f : Fin 57) : Nat :=']
 for a,c in zip(b,b[1:]):
  lines.append(f"  {'if' if a==0 else 'else if'} h : i.val < {c} then arm{tag}375Result{a}to{c}1422 ⟨i.val-{a},by omega⟩ f")
 lines.extend([(f'  else 0'),'',f'theorem mark375_{tag.lower()}_actual1422 (i : Fin {lim}) (f : Fin 57) :',
  f'    (∑ j, ({var} 375 j : ZMod 1009) * flatN1422 (finProdFinEquiv {ij.replace("b.succ","i.succ")}) f) =',
  f'      ({name} i f : ZMod 1009) := by',f'  unfold {name}'])
 level=2
 for a,c in zip(b,b[1:]):
  z=' '*level
  lines += [z+'split',z+'· '+f'let a : Fin {c-a} := ⟨i.val-{a}, by omega⟩',
    z+f'  let b : Fin {lim} := ⟨{a}+a.val, by have := a.isLt; omega⟩',
    z+'  have hb : b = i := Fin.ext (by dsimp [b,a]; omega)',
    z+f'  have hh := arm_{tag.lower()}375_physical{a}to{c}1422 a f',
    z+f'  change (∑ j, ({var} 375 j : ZMod 1009) * flatN1422 (finProdFinEquiv {ij}) f) = _ at hh',
    z+'  simpa only [hb, a] using hh',
    z+'·'];level+=2
 lines += [' '*level+'omega','',f'#print axioms mark375_{tag.lower()}_actual1422','']
lines += '''def mark375Data1422 (a : Fin 12 ⊕ Fin 37) (f : Fin 57) : ZMod 1009 :=
  a.elim (fun i => (mark375XData1422 i f : ZMod 1009))
    (fun j => (mark375YData1422 j f : ZMod 1009))
def mark375Physical1422 (a : Fin 12 ⊕ Fin 37) (f : Fin 57) : ZMod 1009 :=
  a.elim
    (fun i => ∑ j, (y 375 j : ZMod 1009) * flatN1422 (finProdFinEquiv (i.succ,j)) f)
    (fun j => ∑ i, (x 375 i : ZMod 1009) * flatN1422 (finProdFinEquiv (i,j.succ)) f)
theorem mark375_storage_eq_physical1422 : mark375Data1422 = mark375Physical1422 := by
  funext a f
  rcases a with i|j
  · exact (mark375_x_actual1422 i f).symm
  · exact (mark375_y_actual1422 j f).symm
#print axioms mark375_storage_eq_physical1422
'''.splitlines()
out.write_text('\n'.join(lines+['end RectangularH3.Case3aD8Gale','']))
