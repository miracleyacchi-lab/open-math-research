import X2OriginalFixedOwner77_1328
import X2OneOriginalOwnerTable1328
import X2ActualStarComplement1328

namespace RectangularH3.X2
open Submodule LinearMap Module
open scoped BigOperators
variable {G : Type*} {B T : G → Type*}
  [∀ g,Fintype (B g)] [∀ g,Fintype (T g)] {b r : ℕ}

private abbrev H1328 (g : G) := B g ⊕ T g → ℂ

/-- Simultaneous *literal* second factors, (77) and exceptional WC, on
all original owner labels. All planes are fixed before selecting any
basis. The physical table y is then constructed once and used by every
owner's compensators. This establishes the incidence part, not H₀. -/
theorem x2_original_all_owner_incidence1328
    (U : G → Submodule ℂ (Fin b → ℂ)) (next out : G → G)
    (F₀ : ∀ g, H1328 (B:=B) (T:=T) g ≃ₗ[ℂ] U g)
    (site : (Σ g, B g ⊕ T g) ↪ Fin r) (y₀ : Fin r → Fin b → ℂ)
    (W Wp : ∀ g, Submodule ℂ (H1328 (B:=B) (T:=T) g))
    (D0 Ds : ∀ g, H1328 (B:=B) (T:=T) g →ₗ[ℂ] H1328 (B:=B) (T:=T) g)
    (hWp : ∀ g, Wp g ≤ W g) (hDs : ∀ g, Function.Injective (Ds g))
    (hS : ∀ g, Disjoint ((Wp g).map (Ds g)) (W g))
    (hS0 : ∀ g, Disjoint ((Wp g).map (Ds g)) ((W g).map (D0 g)))
    (hPair : ∀ g, Disjoint (U g ⊓ U (next g)) (U g ⊓ U (out g)))
    (hN : ∀ g, finrank ℂ (U g ⊓ U (next g) : Submodule ℂ (Fin b → ℂ)) = finrank ℂ (W g))
    (hWL : ∀ g, finrank ℂ (W g) + finrank ℂ (U g ⊓ U (out g) : Submodule ℂ (Fin b → ℂ)) ≤
      finrank ℂ (H1328 (B:=B) (T:=T) g))
    (h0L : ∀ g, finrank ℂ ((W g).map (D0 g)) +
      finrank ℂ (U g ⊓ U (out g) : Submodule ℂ (Fin b → ℂ)) ≤
      finrank ℂ (H1328 (B:=B) (T:=T) g))
    (hstarL : ∀ g, finrank ℂ ((W g).map (Ds g)) +
      finrank ℂ (U g ⊓ U (out g) : Submodule ℂ (Fin b → ℂ)) ≤
      finrank ℂ (H1328 (B:=B) (T:=T) g))
    (hm : ∀ g, finrank ℂ ((Wp g).map (Ds g)) ≤
      finrank ℂ (U g ⊓ U (out g) : Submodule ℂ (Fin b → ℂ)))
    {L : G → Type*} (w : ∀ g, L g → B g → ℂ)
    (hw : ∀ g l, Sum.elim (w g l) (fun _ => 0) ∈ W g) :
    ∃ (y : Fin r → Fin b → ℂ)
      (F : ∀ g, H1328 (B:=B) (T:=T) g ≃ₗ[ℂ] U g)
      (WC : ∀ g, Submodule ℂ (H1328 (B:=B) (T:=T) g))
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
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  have h (g : G) := x2_original_fixed_owner_77_1328
    (U g) (U (next g)) (U (out g)) (F₀ g)
    (W g) ((W g).map (D0 g)) ((W g).map (Ds g)) ((Wp g).map (Ds g))
    (Submodule.map_mono (hWp g)) (hS g) (hS0 g)
    (hPair g) (hN g) (hWL g) (h0L g) (hstarL g) (hm g)
  choose F h using h
  have hc (g : G) := x2_actual_star_complement1328 (W g) (Wp g) (hWp g)
    (Ds g) (hDs g) ((U (out g)).mkQ.comp ((U g).subtype.comp (F g).toLinearMap))
    ((h g).2.2.2.2.1)
  choose WC hc using hc
  obtain ⟨y,hy₀,hy⟩ := x2_one_original_owner_table1328 U F site y₀
  obtain ⟨v,hv⟩ := x2_original_owner_table_cancellation1328 U F site next y hy w
    (fun g l => by rw [(h g).1]; exact hw g l)
  refine ⟨y,F,WC,v,hy₀,hy,hv,?_⟩
  intro g
  exact ⟨(h g).1,(h g).2.2.1,(h g).2.2.2.2.2.1,(h g).2.2.2.2.2.2,
    (hc g).1,(hc g).2.1,(hc g).2.2.2.1⟩

#print axioms x2_original_all_owner_incidence1328
end RectangularH3.X2
