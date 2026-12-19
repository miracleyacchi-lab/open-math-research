import CoreFanHigherGramAlignment565

namespace RectangularH3.FortyEight.SmallWide
open Matrix

def freezeHigherExtra627 {a b c r : ℕ} {J : Type*}
    (x : Arm293 a b c r ⊕ J → ℂ) : HigherGramExtra565 J c r → ℂ :=
  x ∘ higherGramSplit565 ∘ Sum.inr

/-- A genuine raw motion with both pair arms frozen is read with the
same physical pair parameters; only its third-axis and raw free
coordinates can vary. -/
theorem raw_frozen_physical_readback627 {a b c r E : ℕ} {U V : Type} {J : Type*}
    (e₁ : Fin a ≃ U) (e₂ : Fin b ≃ V)
    (z : HigherAmbientVar412 (HigherLiteralMarks416 (Fin r) U V) (Fin r) (Fin E) → ℂ)
    (x : Arm293 a b c r ⊕ J → ℂ)
    (hx : ∀ i j, x (.inl (i,.inl j))=z (.inl (.inl (i,e₁ j))))
    (hy : ∀ i j, x (.inl (i,.inr (.inl j)))=z (.inl (.inr (i,e₂ j)))) :
    x=higherGramExtension565 e₁ e₂ (freezeHigherExtra627 x) z := by
  funext i
  rcases i with ⟨j,k|(k|k)⟩|j
  · exact hx j k
  · exact hy j k
  · rfl
  · rfl

#print axioms raw_frozen_physical_readback627
end RectangularH3.FortyEight.SmallWide
