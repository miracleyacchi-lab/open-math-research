import CoreFanHigherGramAlignment565
import CoreFanPinnedFixedFrame584

namespace RectangularH3.FortyEight.SmallWide
open Matrix RectangularH3.Contact

/-- Pull any actual raw Gram open to an open of the literal pinned record.
The single fixed pair-basis transform is carried as explicit data. -/
theorem pinned_foreign_gram_open586 {a b c p s k d r E : ℕ} {J : Type*}
    (e₁ : Fin a ≃ HigherFirst432 p s) (e₂ : Fin b ≃ HigherSecond432 k d)
    (mark : Fin k ↪ Fin p) (sel : Fin k ↪ Fin r)
    (P : (Arm293 a b c r ⊕ J → ℂ) → Prop) (hP : Generic P) :
    ∃ (t : HigherGramExtra565 J c r → ℂ)
      (A : Matrix (HigherFirst432 p s) (HigherFirst432 p s) ℂ)
      (B : Matrix (HigherSecond432 k d) (HigherSecond432 k d) ℂ),
      IsUnit A.det ∧ IsUnit B.det ∧
      Generic (fun z : HigherPinnedAmbient571 p s k d r E → ℂ =>
        P (higherGramExtension565 e₁ e₂ t (pinnedFrameAction584 A B (higherPin571 mark sel z)))) := by
  obtain ⟨t,ht⟩ := higher_gram_fixed_extension_generic565 (E:=E) e₁ e₂ P hP
  obtain ⟨A,B,hA,hB,hOpen⟩ := generic_on_fixed_frame584 mark sel ht
  exact ⟨t,A,B,hA,hB,hOpen⟩

#print axioms pinned_foreign_gram_open586
end RectangularH3.FortyEight.SmallWide
