import X2CotypeCommonPhysical1352

namespace RectangularH3.X2
open Module LinearMap Submodule RectangularH3.Contact
variable {G : Type*} [Fintype G]
variable {b : ℕ} {m : G → ℕ}

/-- Actual owner planes, dimensions and both needed incidences obtained
at a common raw point. No owner coordinates are patched after the
intersection witness. -/
theorem x2_cotype_original_planes1352
    (next out : G → G) (hm : ∀ g,m g ≤ b)
    (hPair : ∀ g h : G, g ≠ h → b ≤ m g + m h)
    (hn : ∀g, g ≠ next g) (ho : ∀g, g ≠ out g) (hno : ∀g, next g ≠ out g)
    (hTriple : ∀ g,m g + m (next g) + m (out g) ≤ 2*b) :
    ∃ x : CotypeCoord1352 G b m → ℂ,
      let U := fun g => LinearMap.range (cotypeOwnerEval1352 x g).mulVecLin
      (∀ g, finrank ℂ (U g) = m g) ∧
      (∀ g h, g ≠ h → finrank ℂ (U g ⊓ U h : Submodule ℂ (Fin b → ℂ)) =
        m g + m h - b) ∧
      (∀ g, Disjoint (U g ⊓ U (next g)) (U g ⊓ U (out g))) := by
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  obtain ⟨x,hi,hs,hd⟩ := (x2_cotype_common_physical1352
    (K:=ℂ) next out hm hPair hn ho hno hTriple).nonempty
  let U := fun g => LinearMap.range (cotypeOwnerEval1352 x g).mulVecLin
  have hU (g : G) : finrank ℂ (U g) = m g := by
    dsimp only [U]
    rw [LinearMap.finrank_range_of_inj (hi g),Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  refine ⟨x,hU,?_,hd⟩
  intro g h hne
  change finrank ℂ (U g ⊓ U h : Submodule ℂ (Fin b → ℂ)) = m g + m h - b
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (U g) (U h)
  have hp : U g ⊔ U h = ⊤ := hs g h hne
  rw [hp,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,hU,hU] at hh
  omega

#print axioms x2_cotype_original_planes1352
end RectangularH3.X2
