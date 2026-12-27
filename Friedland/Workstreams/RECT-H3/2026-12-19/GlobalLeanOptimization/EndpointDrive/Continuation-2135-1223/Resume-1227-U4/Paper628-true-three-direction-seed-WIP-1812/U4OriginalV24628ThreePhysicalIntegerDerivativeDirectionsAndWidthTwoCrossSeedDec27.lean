import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.NormNum
import ModularLift
namespace RectangularH3.PaperPencil.V24ThreeBlockSeedDec27
open Matrix
open scoped BigOperators
def x : Fin 6 → Fin 3 → ℤ := ![![12,43,34],![7,94,91],![34,20,43],![63,71,28],![8,50,76],![16,77,4]]
def y : Fin 6 → Fin 5 → ℤ := ![![1,0,0,0,0],![0,1,0,0,0],![0,0,1,0,0],![0,0,0,17,70],![0,0,0,94,74],![0,0,0,36,95]]
def z : Fin 6 → Fin 5 → ℤ := ![![1,0,0,0,0],![0,1,0,0,0],![0,0,1,0,0],![0,0,0,17,15],![0,0,0,49,35],![0,0,0,46,97]]
def dy : Fin 6 → Fin 5 → ℤ := ![![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![85,1,76,0,0],![61,70,96,0,0],![2,5,40,0,0]]
def dz : Fin 6 → Fin 5 → ℤ := ![![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![14,46,29,0,0],![75,46,67,0,0],![30,52,39,0,0]]
def crossX : Fin 6 → Fin 3 → ℤ := ![![12,43,34],![91,34,20],![71,28,17],![15,85,1],![46,29,8],![94,74,49]]
def crossV : Fin 6 → Fin 2 → ℤ := ![![7,94],![43,63],![70,17],![76,14],![50,76],![35,61]]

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
def actualRelation : Matrix (Fin 21) (Fin 3) ℤ := ![![(-1030837081827),896606227713,69785351028363351939],![(-534586953295),(-2170085824325),(-5048146358879014141)],![650414455516,(-5223512853664),(-43930579610602225748)],![(-456085610181),600112644975,35266776287076811413],![0,0,0],![118283006296,(-155635534600),(-9146222175149230808)],![0,0,0],![82163818485,16392102345,(-7091687527299687285)],![(-77234686095),879764523375,2046545821167167895],![(-263681536020),1529722092840,17809694436730632060],![335794181814,(-1702956207771),(-23342738880919067064)],![0,0,0],![(-8840441820),44833669230,614543479822774320],![0,0,0],![94365127080,(-106770709080),(-5958453378629986920)],![82621176120,0,0],![0,165242352240,0],![0,0,(-288550292442665760)],![0,0,0],![0,0,5710106952106806312],![0,0,0]]
def actualProjection : Matrix (Fin 3) (Fin 75) ℤ := ![![0,0,0,16425746155,(-18055764069),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-4426817160),4181102984,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-198700470),1084757074,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,(-500622946535),586602819489,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,71902708780,(-109297864732),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-35763670325),67777797235,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,4020716295,(-5449372281),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,36125560,588110552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-3195973610),4035266198,0,0,0,0,0,0,0,0,0,0]]
def actualDerivativeThree : Matrix (Fin 3) (Fin 3) ℤ := ![![8381793736460815420687140,(-13252766359956446403132780),(-594669010364651561076610464292260)],![(-20958751226152563731071080),22642279220452916112322920,1751627580829179638730429233961480],![1814694334909301318185440,(-5072045322124400370660000),(-155153570668139142126948040535520)]]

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

/-- V24 §6.128's independent width-two cross block, second fixed LCG seed. -/
def crossMatrix : Matrix (Fin 12) (Fin 12) ℤ := fun i j=>
 let X : Fin 3:=⟨i.val/4,by omega⟩
 let Y : Fin 2:=⟨(i.val/2)%2,by omega⟩
 let Z : Fin 2:=⟨i.val%2,by omega⟩
 let p : Fin 6:=⟨j.val/2,by omega⟩
 if p.val<3 then crossX p X * crossV p Y * (if Z.val=j.val%2 then 1 else 0)
 else crossX p X*(if Y.val=j.val%2 then 1 else 0)*crossV p Z
def crossModInverse : Matrix (Fin 12) (Fin 12) (ZMod 101) := ![![31,30,16,47,47,33,89,28,46,30,30,63],![80,38,39,89,95,64,81,73,90,0,39,47],![77,99,11,14,66,41,28,46,60,97,66,88],![33,23,69,51,29,23,13,57,59,25,19,85],![7,83,42,99,45,8,7,13,92,34,98,25],![55,21,28,0,37,8,49,33,22,88,52,43],![76,82,5,45,41,78,19,28,17,47,58,52],![99,93,70,41,2,99,46,77,5,80,19,43],![52,76,56,65,29,26,11,54,47,18,3,34],![8,91,0,54,3,0,34,58,80,3,5,14],![15,14,89,85,32,40,24,89,59,95,43,5],![38,62,19,45,89,56,95,87,99,39,9,86]]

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
