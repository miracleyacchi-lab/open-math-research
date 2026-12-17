import PaperRangeProjection83
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The constant-rank condition implies the exact denominator-cleared
Schur identity for every remaining physical row. -/
namespace RectangularH3.Paper
open Matrix Module
open scoped Matrix
variable {K P F R : Type*} [Field K]
    [Fintype P] [DecidableEq P] [Fintype F] [Fintype R]

def blockMap83 (A : Matrix P P K) (B : Matrix P F K)
    (C : Matrix R P K) (D : Matrix R F K) :
    ((P → K) × (F → K)) →ₗ[K] ((P → K) × (R → K)) :=
  (A.mulVecLin.coprod B.mulVecLin).prod (C.mulVecLin.coprod D.mulVecLin)

theorem constantRank_schur83 (A : Matrix P P K) (B : Matrix P F K)
    (C : Matrix R P K) (D : Matrix R F K)
    (ha : A.det ≠ 0)
    (hr : finrank K (LinearMap.range (blockMap83 A B C D)) ≤ Fintype.card P) :
    A.det • D = C*A.adjugate*B := by
  have hSurj : Function.Surjective ((LinearMap.fst K (P → K) (R → K)).comp
      (blockMap83 A B C D)) := by
    have hu := Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det A).mpr (Ne.isUnit ha))
    intro y
    obtain ⟨x,hx⟩ := hu y
    refine ⟨(x,0),?_⟩
    change A *ᵥ x + B *ᵥ 0=y
    rw [Matrix.mulVec_zero,add_zero,hx]
  have hhr : finrank K (LinearMap.range (blockMap83 A B C D)) ≤ finrank K (P → K) := by
    rwa [Module.finrank_fintype_fun_eq_card]
  have h (v : F → K) : (A.det • D) *ᵥ v = (C*A.adjugate*B) *ᵥ v := by
    let p := -(A.adjugate *ᵥ (B *ᵥ v))
    let q := A.det • v
    have ht : (blockMap83 A B C D (p,q)).1=0 := by
      change A *ᵥ (-(A.adjugate *ᵥ (B *ᵥ v))) + B *ᵥ (A.det • v) = 0
      rw [Matrix.mulVec_neg,Matrix.mulVec_mulVec,Matrix.mul_adjugate,Matrix.smul_mulVec,
        Matrix.one_mulVec,Matrix.mulVec_smul,neg_add_cancel]
    have h0 := rank_bounded_projection83 (blockMap83 A B C D) hSurj hhr (p,q) ht
    have hb := congrArg Prod.snd h0
    change C *ᵥ (-(A.adjugate *ᵥ (B *ᵥ v))) + D *ᵥ (A.det • v) = 0 at hb
    rw [Matrix.mulVec_neg,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mulVec_smul,
      ← Matrix.smul_mulVec] at hb
    exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg,add_comm] using hb)
  classical
  apply Matrix.ext
  intro i j
  have he := congrFun (h (Pi.single j 1)) i
  simpa only [Matrix.mulVec_single_one,Matrix.col_apply] using he

#print axioms constantRank_schur83
end RectangularH3.Paper
