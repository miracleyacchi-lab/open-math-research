import FBPair02KernelV2
import FBIntegerAugmentation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
open Matrix
open scoped BigOperators
namespace RectangularH3.FBOriginalV24.FBPair02Local
open FBPhysicalPair02 FBPair02KernelV2
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩

/-- These are precisely the selected actual ordinary B velocities or
    exclusive-arm precomposition changes before either quotient.
    Width-one unmarked receiver, distinct source/receiver blocks. -/
def Corr (i : Fin 70) : Matrix (Fin 71) (Fin 25) K :=
  if h : rowIndex i < 71 then
    fun l u => if l = (⟨rowIndex i,h⟩ : Fin 71) then (X l u : K) else 0
  else
    fun l u => if u=owner (extraIndex i) then
      (X l (cellI (extraIndex i)) : K) * Y l (cellJ (extraIndex i))
      else 0

theorem ordinaryColumn (i : Fin 70) (h : rowIndex i < 71)
    (d : Fin 14) (u : Fin 25) :
    (JJ * Corr i) d u = JJ d ⟨rowIndex i,h⟩ * (X ⟨rowIndex i,h⟩ u : K) := by
  classical
  let l0 : Fin 71 := ⟨rowIndex i,h⟩
  calc
    (JJ * Corr i) d u = ∑ l, JJ d l * Corr i l u := Matrix.mul_apply
    _ = _ := by
      rw [Finset.sum_eq_single l0]
      · simp [Corr, h, l0]
      · intro l _ ne
        simp [Corr, h, show l ≠ ⟨rowIndex i,h⟩ from ne]
      · simp

theorem exclusiveColumn (i : Fin 70) (h : ¬ rowIndex i < 71)
    (d : Fin 14) (u : Fin 25) :
    (JJ * Corr i) d u =
      if u=owner (extraIndex i) then
        ∑ l : Fin 71, (J d l : K) * X l (cellI (extraIndex i)) * Y l (cellJ (extraIndex i))
      else 0 := by
  calc
    (JJ * Corr i) d u = ∑ l, JJ d l * Corr i l u := Matrix.mul_apply
    _ = _ := by
      by_cases e : u = owner (extraIndex i)
      · simp [Corr, h, e, JJ, mul_assoc]
      · simp [Corr, h, e]

theorem ordinaryProjection (i : Fin 70) (h : rowIndex i < 71)
    (d : Fin 14) (g : Fin 5) :
    (JJ * Corr i * FF.transpose) d g =
      (J d ⟨rowIndex i,h⟩ : K) *
        ∑ u : Fin 25, (F g u : K) * X ⟨rowIndex i,h⟩ u := by
  calc
    (JJ * Corr i * FF.transpose) d g =
        ∑ u, (JJ * Corr i) d u * FF.transpose u g := Matrix.mul_apply
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [ordinaryColumn i h]
      simp only [JJ, FF, Matrix.transpose_apply]
      ac_rfl

theorem exclusiveProjection (i : Fin 70) (h : ¬rowIndex i < 71)
    (d : Fin 14) (g : Fin 5) :
    (JJ * Corr i * FF.transpose) d g =
      (∑ l : Fin 71, (J d l : K) * X l (cellI (extraIndex i)) *
          Y l (cellJ (extraIndex i))) * F g (owner (extraIndex i)) := by
  classical
  calc
    (JJ * Corr i * FF.transpose) d g =
        ∑ u, (JJ * Corr i) d u * FF.transpose u g := Matrix.mul_apply
    _ = _ := by
      rw [Finset.sum_eq_single (owner (extraIndex i))]
      · rw [exclusiveColumn i h, if_pos rfl]
        rfl
      · intro u _ ne
        rw [exclusiveColumn i h, if_neg ne, zero_mul]
      · simp

def flatten (d : Fin 14) (g : Fin 5) : Fin 70 := ⟨d.val*5+g.val,by omega⟩
theorem flatD (d : Fin 14) (g : Fin 5) : deltaIndex (flatten d g) = d := by
  apply Fin.ext
  unfold deltaIndex flatten
  dsimp only
  omega
theorem flatG (d : Fin 14) (g : Fin 5) : normalIndex (flatten d g) = g := by
  apply Fin.ext
  unfold normalIndex flatten
  dsimp only
  omega

/-- Exact complex-correction formula reduced in GF1009: the selected
    row of the stored inverse matrix is the true J*C*F^t entry. -/
theorem actualProjection (i : Fin 70) (d : Fin 14) (g : Fin 5) :
    (JJ * Corr i * FF.transpose) d g = (actualEntry i (flatten d g) : K) := by
  by_cases h : rowIndex i < 71
  · rw [ordinaryProjection i h]
    simp only [actualEntry, dif_pos h, flatD, flatG, castModulo,
      Nat.cast_mul, Nat.cast_sum]
  · rw [exclusiveProjection i h]
    simp only [actualEntry, dif_neg h, flatD, flatG, castModulo,
      Nat.cast_mul, Nat.cast_sum]

theorem selectedTransposeOnto :
    Function.Surjective (natZMatrix 1009 actualEntry).transpose.mulVec := by
  let A := natZMatrix 1009 actualEntry
  have sur : Function.Surjective A.mulVec :=
    Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨_,actual_selected_inverse⟩
  have u : IsUnit A := Matrix.mulVec_surjective_iff_isUnit.mp sur
  have du : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp u
  have dt : IsUnit A.transpose.det := by
    rw [Matrix.det_transpose]
    exact du
  exact Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr dt)

/-- All residual dimensions are spanned by the *selected actual*
    corrections, with a single scalar per selected actual velocity. -/
theorem localOnto (R : Matrix (Fin 14) (Fin 5) K) :
    ∃ l : Fin 70 → K, (∑ i, l i • (JJ * Corr i * FF.transpose)) = R := by
  obtain ⟨l,h⟩ := selectedTransposeOnto (fun j => R (deltaIndex j) (normalIndex j))
  refine ⟨l,?_⟩
  ext d g
  have z := congrFun h (flatten d g)
  change (∑ i : Fin 70, (actualEntry i (flatten d g) : K) * l i) =
    R (deltaIndex (flatten d g)) (normalIndex (flatten d g)) at z
  rw [flatD, flatG] at z
  simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, actualProjection, mul_comm] using z

/-- The complete augmented map for this actual ordered pair is onto GF1009.
    No proof of the complex/global bank inferred yet. -/
theorem pair02Augmented (R : Matrix (Fin 71) (Fin 25) K) :
    ∃ Xfree : Matrix (Fin 57) (Fin 25) K, ∃ Yrad : Matrix (Fin 71) (Fin 20) K,
      ∃ l : Fin 70 → K,
        A0 * Xfree + Yrad * BT.transpose + (∑ i, l i • Corr i)=R := by
  have hF : ∀ x : Fin 25 → K, FF.mulVec x=0 →
      ∃ v, BT.transpose.transpose.mulVec v=x := by
    simpa only [Matrix.transpose_transpose] using kernelReceiver
  exact augmented_surjective A0 BT.transpose JJ FF Corr kernelA0 hF ontoReceiver localOnto R

#print axioms actualProjection
#print axioms selectedTransposeOnto
#print axioms localOnto
#print axioms pair02Augmented
end RectangularH3.FBOriginalV24.FBPair02Local
