import CoreFanWeightedCanonicalShort433
import CoreFanWeightedPrefixMatch434

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial RectangularH3.Contact
open scoped Matrix TensorProduct BigOperators
noncomputable section
variable {a b c r : ℕ} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
local notation "A" => Arm293 a b c r
local notation "V" => (Fin a × Fin b → ℂ)

set_option maxHeartbeats 450000 in
theorem fan_weighted_prefix_rank435
    (e : I ⊕ J ≃ Fiber293 a b c) (U : Finset (Fin r))
    (hD : fanRawPolyDen307 (r:=r) e≠0) (hab : a≤b)
    (outside : Fin a ↪ {i : Fin r // i ∉ Set.range (Function.Embedding.subtype (fun i => i ∈ U))})
    {N : ↥U → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module ℂ (N i)] :
    Generic (fun z : A ⊕ J → ℂ =>
      let m := literalMarkOf294 (z ∘ Sum.inl)
      let f := fanRawWord307 e
      let R := rawRadialSpan313 (z ∘ Sum.inl)
      let L (i : ↥U) := range ((fanWeightedLocalImage430 (z ∘ Sum.inl) i.val).domRestrict
        (ker ((extendedBorder308 Sum.inl f i.val).map (eval z)).mulVecLin))
      (literalJac293 m)*ᵥ(fun p => eval z (f p))=0 →
      ∀ G : Module.Dual ℂ V, G≠0 →
        G∈(extendedContact308 Sum.inl f z).dualAnnihilator →
        (∀ i : ↥U, G∈(range ((extendedPair308 (c:=c) Sum.inl i.val).map (eval z)).mulVecLin).dualAnnihilator) →
        LinearIndependent ℂ (fun i : ↥U => m.x i.val) → LinearIndependent ℂ (fun i : ↥U => m.y i.val) →
      ∀ (p : ↥U → Fin a) (q : ↥U → Fin b),
        (∀ i, m.x i.val (p i)≠0) → (∀ i, m.y i.val (q i)≠0) →
      ∀ Q : ∀ i, (Fin b → ℂ) →ₗ[ℂ] N i,
        (∀ i, ker (Q i)=extendedLow309 Sum.inl f z i.val) →
        (∀ i, LinearIndependent ℂ (fun j : {j : ↥U // j≠i} => Q i (m.y j.val.val))) →
        (∑ i, finrank ℂ (L i)) ≤ finrank ℂ ↥((filteredContactSpace461 (fun p => C (eval z (f p))) (z ∘ Sum.inl) U).map R.mkQ)) := by
  apply (fan_weighted_canonical_short433 e (Function.Embedding.subtype (fun i => i ∈ U)) hD hab outside (N := N)).mono
  intro z hz
  dsimp only at hz ⊢
  intro hf G hG hZ hZi hX hY p q hp hq Q hQ hInd
  rw [← fan_weighted_image_prefix_match434 Sum.inl (fanRawWord307 e) z U]
  exact hz hf G hG hZ hZi hX hY p q hp hq Q hQ hInd

#print axioms fan_weighted_prefix_rank435
end
end RectangularH3.FortyEight.SmallWide
