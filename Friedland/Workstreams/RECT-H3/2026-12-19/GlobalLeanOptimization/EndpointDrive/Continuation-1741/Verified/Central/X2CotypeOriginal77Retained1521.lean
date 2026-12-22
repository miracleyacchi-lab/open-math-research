import X2CotypeOriginalPlanes1352
import X2OriginalAllOwnerIncidence1328

namespace RectangularH3.X2
open Module LinearMap Submodule
open scoped BigOperators
variable {G : Type*} [Fintype G] {B T : G → Type*}
  [∀ g,Fintype (B g)] [∀ g,Fintype (T g)] {b r : ℕ}

private abbrev ownerSpace1521 (g : G) := B g ⊕ T g → ℂ

/-- The actual shared cotype witness reaches the (77) record with its
physical intersection dimensions and disjointness retained. These witnesses
are not recovered later from possibly unrelated specializations. -/
theorem x2_cotype_original_77_retained1521
    (next out : G → G) (m : G → ℕ) (hmCard : ∀ g, Fintype.card (B g ⊕ T g) = m g)
    (hm : ∀ g,m g ≤ b)
    (hPair : ∀ g h : G, g ≠ h → b ≤ m g + m h)
    (hn : ∀g, g ≠ next g) (ho : ∀g, g ≠ out g) (hno : ∀g, next g ≠ out g)
    (hTriple : ∀ g,m g + m (next g) + m (out g) ≤ 2*b)
    (site : (Σ g, B g ⊕ T g) ↪ Fin r) (y₀ : Fin r → Fin b → ℂ)
    (W Wp : ∀ g, Submodule ℂ (ownerSpace1521 (B:=B) (T:=T) g))
    (D0 Ds : ∀ g, ownerSpace1521 (B:=B) (T:=T) g →ₗ[ℂ]
                  ownerSpace1521 (B:=B) (T:=T) g)
    (hWp : ∀ g, Wp g ≤ W g) (hDs : ∀ g, Function.Injective (Ds g))
    (hS : ∀ g, Disjoint ((Wp g).map (Ds g)) (W g))
    (hS0 : ∀ g, Disjoint ((Wp g).map (Ds g)) ((W g).map (D0 g)))
    (hN : ∀ g, m g + m (next g) - b = finrank ℂ (W g))
    (hWL : ∀ g, finrank ℂ (W g) + (m g + m (out g) - b) ≤ m g)
    (h0L : ∀ g, finrank ℂ ((W g).map (D0 g)) + (m g + m (out g) - b) ≤ m g)
    (hstarL : ∀ g, finrank ℂ ((W g).map (Ds g)) + (m g + m (out g) - b) ≤ m g)
    (hmS : ∀ g, finrank ℂ ((Wp g).map (Ds g)) ≤ m g + m (out g) - b)
    {L : G → Type*} (w : ∀ g, L g → B g → ℂ)
    (hw : ∀ g l, Sum.elim (w g l) (fun _ => 0) ∈ W g) :
    ∃ x : CotypeCoord1352 G b m → ℂ,
      let U := fun g => LinearMap.range (cotypeOwnerEval1352 x g).mulVecLin
      (∀ g, finrank ℂ (U g) = m g) ∧
      (∀ g h, g ≠ h → finrank ℂ (U g ⊓ U h : Submodule ℂ (Fin b → ℂ)) = m g + m h - b) ∧
      (∀ g, Disjoint (U g ⊓ U (next g)) (U g ⊓ U (out g))) ∧
      ∃ (y : Fin r → Fin b → ℂ)
        (F : ∀ g, ownerSpace1521 (B:=B) (T:=T) g ≃ₗ[ℂ] U g)
        (WC : ∀ g, Submodule ℂ (ownerSpace1521 (B:=B) (T:=T) g))
        (v : ∀ g, L g → B (next g) ⊕ T (next g) → ℂ),
        (∀ pt, pt ∉ Set.range site → y pt = y₀ pt) ∧
        (∀ g, Fintype.linearCombination ℂ (fun l => y (site ⟨g,l⟩)) =
            (U g).subtype.comp (F g).toLinearMap) ∧
        (∀ g l i, (∑ j, w g l j * y (site ⟨g,.inl j⟩) i) +
          (∑ j, v g l j * y (site ⟨next g,j⟩) i) = 0) ∧
        ∀ g,
          let J := (U g).subtype.comp (F g).toLinearMap
          let Y := (U (out g)).mkQ.comp J
          ((U (next g)).mkQ.comp J).ker = W g ∧
          ((Wp g).map (Ds g)).map J ≤ U g ⊓ U (out g) ∧
          finrank ℂ (((W g).map (D0 g)).map Y) = finrank ℂ ((W g).map (D0 g)) ∧
          finrank ℂ (((W g).map (Ds g)).map Y) =
            finrank ℂ ((W g).map (Ds g)) - finrank ℂ ((Wp g).map (Ds g)) ∧
          Wp g ⊔ WC g = W g ∧ Disjoint (Wp g) (WC g) ∧
          Function.Injective ((Y.comp (Ds g)).comp (WC g).subtype) := by
  obtain ⟨x,hU,hIntersect,hDis⟩ := x2_cotype_original_planes1352 next out hm hPair hn ho hno hTriple
  let U := fun g => LinearMap.range (cotypeOwnerEval1352 x g).mulVecLin
  have hcount (g : G) : finrank ℂ (ownerSpace1521 (B:=B) (T:=T) g) = m g :=
    (Module.finrank_fintype_fun_eq_card ℂ).trans (hmCard g)
  let F₀ (g : G) : ownerSpace1521 (B:=B) (T:=T) g ≃ₗ[ℂ] U g :=
    LinearEquiv.ofFinrankEq _ _ ((hcount g).trans (hU g).symm)
  have hInt (g h : G) (hne : g ≠ h) :
      finrank ℂ (U g ⊓ U h : Submodule ℂ (Fin b → ℂ)) = m g + m h - b :=
    hIntersect g h hne
  have hn' (g : G) := (hInt g (next g) (hn g)).trans (hN g)
  have hWL' g := hWL g
  have h0L' g := h0L g
  have hstarL' g := hstarL g
  have hm' g := hmS g
  refine ⟨x,hU,hIntersect,hDis,x2_original_all_owner_incidence1328 U next out F₀ site y₀ W Wp D0 Ds
    hWp hDs hS hS0 hDis hn' ?_ ?_ ?_ ?_ w hw⟩
  · intro g
    rw [hInt g (out g) (ho g),hcount g]
    exact hWL' g
  · intro g
    rw [hInt g (out g) (ho g),hcount g]
    exact h0L' g
  · intro g
    rw [hInt g (out g) (ho g),hcount g]
    exact hstarL' g
  · intro g
    rw [hInt g (out g) (ho g)]
    exact hm' g

#print axioms x2_cotype_original_77_retained1521
end RectangularH3.X2
