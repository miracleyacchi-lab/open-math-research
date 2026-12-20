import SixOneLiteralIntegratedM
import SixOneActualThirdCoords
import SixOneReceiverToGrid145
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators Matrix
open Polynomial Matrix SixOneLiteralOwner
noncomputable section

private theorem trueTangentSpan_reindex_label {A B C I J : Type*}
    (e : I ≃ J) (x : J → A → ℂ) (y : J → B → ℂ) (z : J → C → ℂ) :
    trueTangentSpan (x ∘ e) (y ∘ e) (z ∘ e) = trueTangentSpan x y z := by
  unfold trueTangentSpan
  congr 1
  ext T
  constructor
  · rintro (⟨i,v,h⟩|⟨i,v,h⟩|⟨i,v,h⟩)
    · exact Or.inl ⟨e i,v,h⟩
    · exact Or.inr (Or.inl ⟨e i,v,h⟩)
    · exact Or.inr (Or.inr ⟨e i,v,h⟩)
  · rintro (⟨j,v,h⟩|⟨j,v,h⟩|⟨j,v,h⟩)
    · exact Or.inl ⟨e.symm j,v,by simpa [Function.comp_def] using h⟩
    · exact Or.inr (Or.inl ⟨e.symm j,v,by simpa [Function.comp_def] using h⟩)
    · exact Or.inr (Or.inr ⟨e.symm j,v,by simpa [Function.comp_def] using h⟩)

theorem actualSixOne_grid_of_same_receiver {a b c r : ℕ}
    {L K : Fin a → Type*} [∀ g,Fintype (L g)] [∀ g,Fintype (K g)]
    {D E : Type*} [Fintype D] [Fintype E] {J : D → Type*} [∀ d,Fintype (J d)]
    (e : Fin r ≃ Sigma L)
    (Q : (g : Fin a) → (Fin b → ℂ) →ₗ[ℂ] (K g → ℂ))
    (Y : (i : Fin a) → Module.Basis (L i) ℂ (LinearMap.ker (Q i)))
    (z : Sigma L → Fin c → ℂ)
    (V₀ V₁ : Sigma L → Fin a → ℂ) (owner : D → Sigma L) (nb : (d : D) → J d → Sigma L)
    (hbase : ∀ d j, ownRadialBase (nb d j) = ownRadialBase (owner d))
    (s : (d : D) → J d → ℂ) (removed : Fin a → Set (Sigma L))
    (W : Matrix (Sigma J) E ℂ) (R : Matrix ((Sigma L × Fin a) ⊕ (Sigma L × Fin b)) E ℂ)
    (hR : actualSixOneO Q (fun l => (Y l.1 l.2).val) z * R =
      actualSixOneProjectedBC Q V₀ owner nb s (fun l => (Y l.1 l.2).val) z * W)
    (hthird : ∀ t : ownerIndex (Fin a) (Fin c) K → ℂ,
      actualThirdQ removed z t = 0 →
      ∃ u, (epsActual (actualSixOneO Q (fun l => (Y l.1 l.2).val) z)
        (actualSixOneProjectedBC Q V₀ owner nb s (fun l => (Y l.1 l.2).val) z)
        (actualSixOneProjectedBC Q V₁ owner nb s (fun l => (Y l.1 l.2).val) z) 0).mulVec u=t)
    (hreceiver : Function.Surjective (fun u =>
      actualThirdQ removed z ((Matrix.fromCols (actualSixOneO Q (fun l => (Y l.1 l.2).val) z)
        (actualSixOneProjectedBC Q V₁ owner nb s (fun l => (Y l.1 l.2).val) z * W)).mulVec u))) :
    GridSpan a b c r := by
  let _ : Fintype (ownerIndex (Fin a) (Fin c) K) :=
    inferInstanceAs (Fintype (Sigma (fun g : Fin a => K g × Fin c)))
  let y : Sigma L → Fin b → ℂ := fun l => (Y l.1 l.2).val
  refine grid_of_common_receiver_reduction (flatOwnerQ Q) (actualThirdQ removed z)
    (actualSixOneO Q y z) (actualSixOneProjectedBC Q V₀ owner nb s y z)
    (actualSixOneProjectedBC Q V₁ owner nb s y z) W R hR hthird hreceiver
    (ownRadialBase ∘ e) (fun ε => actualAffineV V₀ V₁ ε ∘ e)
    (y ∘ e) (z ∘ e) (actualSixOneM V₀ V₁ owner nb s y z)
    (fun _ => 1) (by intro ε hε; simp) ?_ ?_ ?_
  · intro ε _ T hT
    exact actualSixOneM_howner Q V₀ V₁ owner nb s Y z ε T hT
  · intro ε _ u
    exact actualSixOneM_hfactor Q V₀ V₁ owner nb s y z ε u
  · intro ε δ _ hδ _ j
    change _ ∈ trueTangentSpan
      ((fun l => radialFactor (ownRadialBase l) (actualAffineV V₀ V₁ ε l) δ) ∘ e) (y ∘ e) (z ∘ e)
    rw [trueTangentSpan_reindex_label]
    exact actualSixOneM_hActual V₀ V₁ owner nb hbase s y z ε δ hδ j

end
end RectangularH3.FirstAxes.SixOne
