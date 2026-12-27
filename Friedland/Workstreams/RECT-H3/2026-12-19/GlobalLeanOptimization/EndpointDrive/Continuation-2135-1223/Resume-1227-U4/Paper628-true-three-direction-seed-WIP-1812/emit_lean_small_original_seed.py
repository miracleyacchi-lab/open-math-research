from pathlib import Path
import json,sympy as S,itertools as I
P=Path(__file__).resolve().parent;d=json.loads((P/'original-seed-and-three-exact-relations.json').read_text())
def vec(v):
 return '!['+','.join(vec(x) if isinstance(x,list) else ('('+str(x)+')' if x<0 else str(x)) for x in v)+']'
s='''import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.NormNum
import ModularLift
namespace RectangularH3.PaperPencil.V24ThreeBlockSeedDec27
open Matrix
open scoped BigOperators
'''
for n,key in [('x','xs'),('y','ys'),('z','zs'),('dy','doty'),('dz','dotz')]:
 shape=len(d[key]);width=len(d[key][0])
 s+=f"def {n} : Fin {shape} → Fin {width} → ℤ := {vec(d[key])}\n"
for n,key in [('crossX','crossX'),('crossV','crossV')]:
 shape=len(d[key]);width=len(d[key][0])
 s+=f"def {n} : Fin {shape} → Fin {width} → ℤ := {vec(d[key])}\n"
s+='''
/-- V24 §6.128 original 6-point tangent columns; literal all three arms. -/
def trueEntry (i : Fin 3) (j k : Fin 5) (p : Fin 6) (t : Fin 13) : ℤ :=
 if t.val<3 then (if i.val=t.val then 1 else 0)*y p j*z p k
 else if t.val<8 then x p i*(if j.val=t.val-3 then 1 else 0)*z p k
 else x p i*y p j*(if k.val=t.val-8 then 1 else 0)

def trueDerivative (i : Fin 3) (j k : Fin 5) (p : Fin 6) (t : Fin 13) : ℤ :=
 if t.val<3 then (if i.val=t.val then 1 else 0)*(dy p j*z p k+y p j*dz p k)
 else if t.val<8 then x p i*(if j.val=t.val-3 then 1 else 0)*dz p k
 else x p i*dy p j*(if k.val=t.val-8 then 1 else 0)

def rowX (i : Fin 75) : Fin 3 := ⟨i.val/25, by omega⟩
def rowY (i : Fin 75) : Fin 5 := ⟨(i.val/5)%5, by omega⟩
def rowZ (i : Fin 75) : Fin 5 := ⟨i.val%5, by omega⟩
def colP (j : Fin 78) : Fin 6 := ⟨j.val/13, by omega⟩
def colT (j : Fin 78) : Fin 13 := ⟨j.val%13, by omega⟩
def smallP (j : Fin 21) : Fin 6 := ⟨3+j.val/7, by omega⟩
def smallT (j : Fin 21) : Fin 13 :=
 ⟨if j.val%7<3 then j.val%7
   else if j.val%7<5 then 3+(j.val%7-3)+3
   else 8+(j.val%7-5)+3, by omega⟩

def originalM : Matrix (Fin 75) (Fin 78) ℤ :=
 fun i j=>trueEntry (rowX i) (rowY i) (rowZ i) (colP j) (colT j)

def originalU : Matrix (Fin 12) (Fin 21) ℤ :=
 fun i j=>trueEntry ⟨i.val/4, by omega⟩
   ⟨3+(i.val/2)%2,by omega⟩ ⟨3+i.val%2,by omega⟩ (smallP j) (smallT j)

def originalV : Matrix (Fin 75) (Fin 21) ℤ :=
 fun i j=>trueDerivative (rowX i) (rowY i) (rowZ i) (smallP j) (smallT j)
'''
s+=f"def actualRelation : Matrix (Fin 21) (Fin 3) ℤ := {vec(d['relations'])}\n"
s+=f"def actualProjection : Matrix (Fin 3) (Fin 75) ℤ := {vec(d['projection'])}\n"
s+=f"def actualDerivativeThree : Matrix (Fin 3) (Fin 3) ℤ := {vec(d['derivativeThree'])}\n"
s+='''
/-- Three exact integer relations of the original 21 supported columns. -/
theorem original_relation_kills_supported_tangent_dec27 :
 originalU * actualRelation = 0 := by
  ext i j
  revert i j
  decide +kernel
/-- Three covectors on the ORIGINAL 75 coordinate cells, not a new quotient. -/
theorem actual_three_covectors_kill_the_whole_original_tangent_dec27 :
 actualProjection * originalM = 0 := by
  ext i j
  revert i j
  decide +kernel
theorem original_three_linear_derivative_readout_dec27 :
 actualProjection * originalV * actualRelation = actualDerivativeThree := by
  ext i j
  revert i j
  decide +kernel
theorem original_three_derivative_det_mod101_ne_zero_dec27 :
 (actualDerivativeThree.map (Int.castRingHom (ZMod 101))).det ≠ 0 := by
  decide +kernel
theorem original_three_derivative_det_complex_ne_zero_dec27 :
 (actualDerivativeThree.map (Int.castRingHom ℂ)).det ≠ 0 :=
 RectangularH3.int_det_nonzero_of_mod (F:=ℂ) _ original_three_derivative_det_mod101_ne_zero_dec27
'''
XX=d['crossX'];VV=d['crossV']
W=S.Matrix([[(XX[k][i]*VV[k][y]*int(z==j) if k<3 else XX[k][i]*int(y==j)*VV[k][z]) for k in range(6) for j in range(2)] for i,y,z in I.product(range(3),range(2),range(2))])
invW=[[int(x) for x in row] for row in W.inv_mod(101).tolist()]
s+='''
/-- V24 §6.128's independent width-two cross block, second fixed LCG seed. -/
def crossMatrix : Matrix (Fin 12) (Fin 12) ℤ := fun i j=>
 let X : Fin 3:=⟨i.val/4,by omega⟩
 let Y : Fin 2:=⟨(i.val/2)%2,by omega⟩
 let Z : Fin 2:=⟨i.val%2,by omega⟩
 let p : Fin 6:=⟨j.val/2,by omega⟩
 if p.val<3 then crossX p X * crossV p Y * (if Z.val=j.val%2 then 1 else 0)
 else crossX p X*(if Y.val=j.val%2 then 1 else 0)*crossV p Z
'''
s+=f"def crossModInverse : Matrix (Fin 12) (Fin 12) (ZMod 101) := {vec(invW)}\n"
s+='''
theorem cross_original_width_two_mod_right_inverse_dec27 :
 crossMatrix.map (Int.castRingHom (ZMod 101))*crossModInverse=1 := by
  ext i j
  revert i j
  decide +kernel
theorem cross_original_width_two_actual_complex_surjective_dec27 :
 Function.Surjective (crossMatrix.map (Int.castRingHom ℂ)).mulVec :=
 RectangularH3.int_matrix_surjective_of_mod_rightInverse _ _ cross_original_width_two_mod_right_inverse_dec27

#print axioms original_relation_kills_supported_tangent_dec27
#print axioms actual_three_covectors_kill_the_whole_original_tangent_dec27
#print axioms original_three_linear_derivative_readout_dec27
#print axioms original_three_derivative_det_complex_ne_zero_dec27
#print axioms cross_original_width_two_actual_complex_surjective_dec27
end RectangularH3.PaperPencil.V24ThreeBlockSeedDec27
'''
(P.parent/'source/U4OriginalV24628ThreePhysicalIntegerDerivativeDirectionsAndWidthTwoCrossSeedDec27.lean').write_text(s)
