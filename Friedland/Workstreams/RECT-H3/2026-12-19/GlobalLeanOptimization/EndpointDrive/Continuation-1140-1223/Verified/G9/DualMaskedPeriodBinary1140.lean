import DualMaskedPeriodLift1140
import MaskedPeriodBinary1140

namespace RectangularH3.MaskedPeriod1140
open FastBinary
open Binary (factor accum index)

theorem binary_dual_mask_witness1140 {D : Data} {a b d r : Nat}
    (S T : Finset (Fin r))
    (h : ∀ (i : Fin a) (j : Fin b) (k : Fin d),
      accum (block D a b d i j k) r = 2^(index (a:=a) (b:=b) (c:=d) (i,j,k)))
    (hyzero : ∀ t : Fin r, t∉T → ∀ j : Fin b, factor D.y r b t j=0)
    (hzzero : ∀ t : Fin r, t∉S → ∀ k : Fin d, factor D.z r d t k=0) :
    ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ,
      ∃ Z : Fin r → Fin d → ℂ,
        Function.Surjective (tangentMatrix X (liftMask T Y) (liftMask S Z)).mulVec := by
  have hy : liftMask T (factor D.y r b)=factor D.y r b := by
    funext t k
    unfold liftMask
    split
    · rfl
    · exact (hyzero t ‹_› k).symm
  have hz : liftMask S (factor D.z r d)=factor D.z r d := by
    funext t k
    unfold liftMask
    split
    · rfl
    · exact (hzzero t ‹_› k).symm
  apply complex_dual_mask_of_mod1140 S T (factor D.x r a) (factor D.y r b) (factor D.z r d)
  rw [hy,hz]
  exact binary_surj_of_rows1140 h

#print axioms binary_dual_mask_witness1140
end RectangularH3.MaskedPeriod1140
