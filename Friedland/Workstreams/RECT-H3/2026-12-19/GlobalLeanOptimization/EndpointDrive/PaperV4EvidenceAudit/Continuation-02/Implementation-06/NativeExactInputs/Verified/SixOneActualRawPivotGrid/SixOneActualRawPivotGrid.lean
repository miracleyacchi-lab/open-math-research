import SixOneActualRemovedHthird
import SixOneActualToGrid
import SixOneActualExactHR
namespace RectangularH3.FirstAxes.SixOne
open SixOneLiteralOwner Matrix
open scoped BigOperators
noncomputable section

theorem actualSixOne_grid_of_raw_pivot_receiver {a b c r : ℕ}
    {L K : Fin a → Type*} [∀ g,Fintype (L g)] [∀ g,Fintype (K g)]
    {D : Type*} [Fintype D] [DecidableEq D] {J : D → Type*} [∀ d,Fintype (J d)]
    (e : Fin r ≃ Sigma L)
    (Q : (g : Fin a) → (Fin b → ℂ) →ₗ[ℂ] (K g → ℂ))
    (Y : (i : Fin a) → Module.Basis (L i) ℂ (LinearMap.ker (Q i)))
    (z : Sigma L → Fin c → ℂ)
    (V₀ V₁ : Sigma L → Fin a → ℂ) (owner : D → Sigma L) (nb : (d : D) → J d → Sigma L)
    (hbase : ∀ d j, ownRadialBase (nb d j) = ownRadialBase (owner d))
    (s : (d : D) → J d → ℂ) (g₁ g₂ : D → Fin a)
    (hne : ∀ d, g₁ d ≠ g₂ d)
    (hQ : ∀ g, Function.Surjective (Q g)) (hs : ∀ d j, s d j ≠ 0)
    (hV : ∀ d j g, V₀ (nb d j) g - V₀ (owner d) g =
      if g=g₁ d ∨ g=g₂ d then s d j else 0)
    (hPivot : let y : Sigma L → Fin b → ℂ := fun l => (Y l.1 l.2).val
      ∀ d (u : K (g₁ d) → ℂ) (v : K (g₂ d) → ℂ), ∃ (w : J d → ℂ) (α β : ℂ),
      (∀ k, α * Q (g₁ d) (y (owner d)) k + ∑ j, Q (g₁ d) (y (nb d j)) k * w j = u k) ∧
      (∀ k, β * Q (g₂ d) (y (owner d)) k + ∑ j, Q (g₂ d) (y (nb d j)) k * w j = v k))
    (w : (d : D) → J d → ℂ)
    (h₁ : let y : Sigma L → Fin b → ℂ := fun l => (Y l.1 l.2).val
      ∀ d, ∃ α : ℂ, ∀ k, ∑ j, Q (g₁ d) (y (nb d j)) k * w d j =
      α * Q (g₁ d) (y (owner d)) k)
    (h₂ : let y : Sigma L → Fin b → ℂ := fun l => (Y l.1 l.2).val
      ∀ d, ∃ β : ℂ, ∀ k, ∑ j, Q (g₂ d) (y (nb d j)) k * w d j =
      β * Q (g₂ d) (y (owner d)) k)
    (hreceiver : let y : Sigma L → Fin b → ℂ := fun l => (Y l.1 l.2).val
      Function.Surjective (fun u =>
      actualThirdQ (actualRemovedLabels owner g₁ g₂) z ((Matrix.fromCols (actualSixOneO Q y z)
        (actualSixOneProjectedBC Q V₁ owner nb s y z * literalKernelWeights w)).mulVec u))) :
    GridSpan a b c r := by
  classical
  let y : Sigma L → Fin b → ℂ := fun l => (Y l.1 l.2).val
  obtain ⟨R,hR⟩ := actualSixOne_exact_hR_of_full_kernel Q V₀ owner nb s y z w g₁ g₂ hs hV h₁ h₂
  exact actualSixOne_grid_of_same_receiver e Q Y z V₀ V₁ owner nb hbase s
    (actualRemovedLabels owner g₁ g₂) (literalKernelWeights w) R hR
    (actualSixOne_removed_hthird Q V₀ V₁ owner nb s y z g₁ g₂ hne hQ hs hV hPivot) hreceiver
end
end RectangularH3.FirstAxes.SixOne
