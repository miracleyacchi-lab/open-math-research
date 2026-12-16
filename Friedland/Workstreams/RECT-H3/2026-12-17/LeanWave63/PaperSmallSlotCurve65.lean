import PaperSmallSlotPolynomial64
import PaperArcSolve65
open scoped Polynomial BigOperators
namespace RectangularH3.Paper.SmallSeam
open RectangularH3.PaperArc65
abbrev CM := Matrix (Fin 20) (Fin 20) ℂ
abbrev QM := Matrix (Fin 20) (Fin 10) ℂ

theorem dx_scale (t : ℂ) (v : SlotC) (r : Nat) : dx (t • v) r=t*dx v r := by
  simp only [dx,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

theorem dy_scale (t : ℂ) (v : SlotC) (r : Nat) : dy (t • v) r=t*dy v r := by
  simp only [dy,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

theorem cross_scale (t : ℂ) (v : SlotC) : crossTerm (t • v)=t^2 • crossTerm v := by
  funext k
  simp only [crossTerm,dx_scale,dy_scale,Pi.smul_apply,smul_eq_mul]
  ring

theorem direction_scale (j : Fin 20) (t : ℂ) (v : SlotC) :
    moveDirection j (t • v)=t • moveDirection j v := by
  unfold moveDirection
  rw [←(directionFrame (moveLabel j)).map_smul,Prod.smul_mk,smul_zero]

noncomputable def firstCore (w : Moves) : CM :=
  fun j i => (seedFrame.symm (moveDirection j (w j))).1 (moveLabel i)
noncomputable def secondCore (w : Moves) : CM :=
  fun j i => (seedFrame.symm (crossTerm (w j))).1 (moveLabel i)

theorem mixed_matrix (s w : Moves) : mixedTerm s w=firstCore w * Matrix.of s := by
  funext j k
  change responseCoeffs s (seedFrame.symm (moveDirection j (w j))).1 k=_
  rw [responseCoeffs_apply,Matrix.mul_apply]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,firstCore,Matrix.of_apply]

theorem cubic_matrix (s w : Moves) : cubicTerm s w=secondCore w * Matrix.of s := by
  funext j k
  change responseCoeffs s (seedFrame.symm (crossTerm (w j))).1 k=_
  rw [responseCoeffs_apply,Matrix.mul_apply]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,secondCore,Matrix.of_apply]

theorem firstCore_scale (t : ℂ) (w : Moves) : firstCore (t • w)=t • firstCore w := by
  ext j i
  simp [firstCore,direction_scale]

theorem secondCore_scale (t : ℂ) (w : Moves) :
    secondCore (t • w)=t^2 • secondCore w := by
  ext j i
  simp [secondCore,cross_scale]

theorem quadratic_scale (t : ℂ) (w : Moves) :
    quadraticTerm (t • w)=t^2 • quadraticTerm w := by
  funext j
  simp [quadraticTerm,cross_scale]

noncomputable def curveCore (w : Moves) : Matrix (Fin 20) (Fin 20) ℂ[X] :=
  fun i j => (if i=j then 1 else 0) + Polynomial.X * Polynomial.C (firstCore w i j)
    + Polynomial.X^2 * Polynomial.C (secondCore w i j)
noncomputable def curveSlot (w : Moves) : Matrix (Fin 20) (Fin 10) ℂ[X] :=
  fun i j => Polynomial.C (movingPartial w i j) + Polynomial.X * Polynomial.C (quadraticTerm w i j)

theorem curveCore_eval (w : Moves) (t : ℂ) :
    evalM t (curveCore w)=1+t • firstCore w+t^2 • secondCore w := by
  ext i j
  by_cases h : i=j <;>
    (simp [evalM,curveCore,h,smul_eq_mul]; ring)

theorem curveSlot_eval (w : Moves) (t : ℂ) :
    evalM t (curveSlot w)=Matrix.of (movingPartial w)+t • Matrix.of (quadraticTerm w) := by
  ext i j
  simp [evalM,curveSlot,smul_eq_mul]
  ring

theorem curveCore_origin (w : Moves) : evalM 0 (curveCore w)=1 := by
  rw [curveCore_eval]
  simp

theorem curveSlot_origin (w : Moves) : evalM 0 (curveSlot w)=Matrix.of (movingPartial w) := by
  rw [curveSlot_eval]
  simp

theorem jointF_curve (s w : Moves) (t : ℂ) :
    jointF s (t • w)=evalM t (curveCore w) * Matrix.of s + t • evalM t (curveSlot w) := by
  rw [deformation_polynomial,mixed_matrix,cubic_matrix,firstCore_scale,secondCore_scale,
    quadratic_scale,map_smul,curveCore_eval,curveSlot_eval]
  simp only [Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,smul_add,smul_smul,pow_two]
  funext j k
  change s j k + t * movingPartial w j k + (t*t) * quadraticTerm w j k +
    t * (firstCore w * Matrix.of s) j k + (t*t) * (secondCore w * Matrix.of s) j k = _
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul]
  ring

noncomputable def markedPoint (i : Fin 6) : SpaceC :=
  seedFrame (Pi.single (Fin.castAdd 20 i) 1,0)

theorem evalPsi_mark (s : Moves) (i : Fin 6) : evalPsi s (markedPoint i)=0 := by
  rw [markedPoint,evalPsi_apply,LinearEquiv.symm_apply_apply,zero_add,responseCoeffs_apply]
  apply Finset.sum_eq_zero
  intro j _
  have h : moveLabel j≠Fin.castAdd 20 i := by
    intro h
    have he := congrArg Fin.val h
    change 6+j.val=i.val at he
    omega
  simp [h]

#print axioms jointF_curve
#print axioms evalPsi_mark
end RectangularH3.Paper.SmallSeam
