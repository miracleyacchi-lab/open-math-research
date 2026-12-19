import CoreFanActualContactGram370
import CoreFanActualContactSecond370

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Contact
noncomputable section

/-- On a single genuine Gram principal open, the positive actual contact
branch supplies the rank needed for stationary saturation at every label. -/
theorem actual_contact_gram_positive370 {a b c r : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (s : I ⊕ J ≃ Fiber293 a b c) (h : ¬ ComplexSpan a b c r)
    (hR : ∀ u : Arm293 a b c r → ℂ,
      ((literalJacPoly294 a b c r).map (eval u)).rank ≤ Fintype.card I)
    (hSeed : ∃ u : Arm293 a b c r → ℂ,
      Function.Injective (((literalJacPoly294 a b c r).map (eval u)).submatrix
        _root_.id (s ∘ Sum.inl)).mulVec)
    (x₀ : Fin a) (y₀ : Fin b) (hc : L a b < c) :
    Generic (fun x : Arm293 a b c r ⊕ J → ℂ =>
      let u := x ∘ Sum.inl
      let T := slices293 (fun i => eval x (fanRawWord307 s i))
      let R := rawRadialSpan313 u
      let K := ker T.transpose.mulVecLin
      let S := (extendedContact308 Sum.inl (fanRawWord307 s) x).map R.mkQ
      let U := fun i : Fin r => (rawPairTangent313 u i).map R.mkQ
      (∀ i, 0 < finrank ℂ (S ⊓ U i : Submodule ℂ _)) →
        S = (⨆ i, K.map R.mkQ ⊓ U i) ∧ ∀ i, S ⊓ U i = K.map R.mkQ ⊓ U i) := by
  refine (((actual_contact_gram_quotient370 s h hR hSeed).and
    (fan_nonzero_pair_open313 (σ:=Arm293 a b c r ⊕ J) Sum.inl x₀ y₀)).and
    (fan_defect_slice_max_open315 h s hR hSeed)).mono ?_
  intro x ⟨⟨hSat,hX⟩,hf,_⟩
  dsimp only at hSat ⊢
  intro hpos
  rw [eval_literalJac294] at hf
  exact hSat fun i => actual_contact_second_preimage370 Sum.inl (fanRawWord307 s) x
    hf i x₀ y₀ (hX i).1 (hX i).2 hc (hpos i)

#print axioms actual_contact_gram_positive370
end
end RectangularH3.FortyEight.SmallWide
