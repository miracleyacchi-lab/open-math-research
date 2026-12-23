import MaskedPeriodLift1140
import FastBinaryTangent

namespace RectangularH3.MaskedPeriod1140
open FastBinary
open Binary (bit val coeff factor accum index index_injective bit_accum)
open scoped BigOperators

/-- The rowwise check has exactly the original literal tangent as its
left factor. Splitting the check into row shards does not alter it. -/
theorem binary_surj_of_rows1140 {D : Data} {a b d r : Nat}
    (h : ∀ (i : Fin a) (j : Fin b) (k : Fin d),
      accum (block D a b d i j k) r = 2^(index (a:=a) (b:=b) (c:=d) (i,j,k))) :
    Function.Surjective
      (tangentMatrix (factor D.x r a) (factor D.y r b) (factor D.z r d)).mulVec := by
  apply Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
  refine ⟨response D a b d r,?_⟩
  ext ⟨i,j,k⟩ l
  let q := fun v : ArmIndex a b d r => response D a b d r v l
  change (tangentMatrix (factor D.x r a) (factor D.y r b) (factor D.z r d)).mulVec q (i,j,k) = _
  rw [tangentMatrix_action,Matrix.one_apply]
  calc
    _ = bit (accum (block D a b d i j k) r) (index l) := by
      rw [bit_accum]
      apply Finset.sum_congr rfl
      intro t _
      exact (bit_block D a b d i j k t (index l)).symm
    _ = _ := by
      rw [h i j k, bit, Nat.testBit_two_pow]
      simp [val,index_injective.eq_iff]

theorem binary_mask_witness1140 {D : Data} {a b d r : Nat} (S : Finset (Fin r))
    (h : ∀ (i : Fin a) (j : Fin b) (k : Fin d),
      accum (block D a b d i j k) r = 2^(index (a:=a) (b:=b) (c:=d) (i,j,k)))
    (hzero : ∀ t : Fin r, t∉S → ∀ k : Fin d, factor D.z r d t k=0) :
    ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ,
      ∃ Z : Fin r → Fin d → ℂ,
        Function.Surjective (tangentMatrix X Y (liftMask S Z)).mulVec := by
  have hz : liftMask S (factor D.z r d)=factor D.z r d := by
    funext t k
    unfold liftMask
    split
    · rfl
    · exact (hzero t ‹_› k).symm
  apply complex_mask_of_mod1140 S (factor D.x r a) (factor D.y r b) (factor D.z r d)
  rw [hz]
  exact binary_surj_of_rows1140 h
#print axioms binary_surj_of_rows1140
#print axioms binary_mask_witness1140
end RectangularH3.MaskedPeriod1140
