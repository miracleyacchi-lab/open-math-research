import SixOneActualEtaReadback
import SixOneActualRawPivotGrid
namespace RectangularH3.FirstAxes.SixOne
open SixOneLiteralOwner Matrix Polynomial
open scoped BigOperators
noncomputable section

theorem actualSixOne_grid_of_zero_eta {a b c r : ℕ}
    {L K : Fin a → Type*} [∀ g,Fintype (L g)] [∀ g,Fintype (K g)]
    {D T : Type*} [Fintype D] [DecidableEq D] [Fintype T] {J : D → Type*} [∀ d,Fintype (J d)]
    (e : Fin r ≃ Sigma L)
    (Q : (g : Fin a) → (Fin b → ℂ) →ₗ[ℂ] (K g → ℂ))
    (Y : (i : Fin a) → Module.Basis (L i) ℂ (LinearMap.ker (Q i)))
    (z : Sigma L → Fin c → ℂ)
    (owner : D → Sigma L) (nb : (d : D) → J d → Sigma L)
    (hbase : ∀ d j, (nb d j).1 = (owner d).1)
    (base shift : Sigma L → ℂ) (vel : Sigma L → Fin a → ℂ) (same : Sigma J → Bool)
    (f₁ f₂ : Fin a → Fin a) (hne : ∀ d, f₁ (owner d).1 ≠ f₂ (owner d).1)
    (hQ : ∀ g, Function.Surjective (Q g))
    (hPivot : let y : Sigma L → Fin b → ℂ := fun l => (Y l.1 l.2).val
      let g₁ : D → Fin a := fun d => f₁ (owner d).1
      let g₂ : D → Fin a := fun d => f₂ (owner d).1
      ∀ d (u : K (g₁ d) → ℂ) (v : K (g₂ d) → ℂ), ∃ (w : J d → ℂ) (α β : ℂ),
      (∀ k, α * Q (g₁ d) (y (owner d)) k + ∑ j, Q (g₁ d) (y (nb d j)) k * w j = u k) ∧
      (∀ k, β * Q (g₂ d) (y (owner d)) k + ∑ j, Q (g₂ d) (y (nb d j)) k * w j = v k))
    (w : (d : D) → J d → ℂ)
    (h₁ : let y : Sigma L → Fin b → ℂ := fun l => (Y l.1 l.2).val
      let g₁ : D → Fin a := fun d => f₁ (owner d).1
      ∀ d, ∃ α : ℂ, ∀ k, ∑ j, Q (g₁ d) (y (nb d j)) k * w d j =
      α * Q (g₁ d) (y (owner d)) k)
    (h₂ : let y : Sigma L → Fin b → ℂ := fun l => (Y l.1 l.2).val
      let g₂ : D → Fin a := fun d => f₂ (owner d).1
      ∀ d, ∃ β : ℂ, ∀ k, ∑ j, Q (g₂ d) (y (nb d j)) k * w d j =
      β * Q (g₂ d) (y (owner d)) k)
    (frame : let R : Fin a → Set (Sigma L) := actualRemovedLabels owner (fun d => f₁ (owner d).1) (fun d => f₂ (owner d).1)
      ((g : Sigma K) → (Fin c → ℂ) ⧸ SixOneThirdRemoved.removed (fun r : Sigma K => R r.1) z g)
        ≃ₗ[ℂ] (T → ℂ))
    (hc : ∀ j, same j = true → base (nb j.1 j.2) - base (owner j.1) = 0)
    (hd : ∀ j, (SixOneEta.den (same j) (base (nb j.1 j.2) - base (owner j.1))
      (shift (nb j.1 j.2) - shift (owner j.1))).eval 0 ≠ 0)
    (hzero : let y : Sigma L → Fin b → ℂ := fun l => (Y l.1 l.2).val
      let R := actualRemovedLabels owner (fun d => f₁ (owner d).1) (fun d => f₂ (owner d).1)
      Function.Surjective (fun u => actualThirdQ R z
        ((fromCols (actualSixOneO Q y z)
          ((Matrix.of fun (r : ownerIndex (Fin a) (Fin c) K) (j : Sigma J) =>
            (Q r.1 (y (nb j.1 j.2)) r.2.1 * z (owner j.1) r.2.2) *
            (if same j then (vel (nb j.1 j.2) r.1 - vel (owner j.1) r.1) /
              (shift (nb j.1 j.2) - shift (owner j.1)) else 0)) * literalKernelWeights w)).mulVec u))) :
    GridSpan a b c r := by
  classical
  let y : Sigma L → Fin b → ℂ := fun l => (Y l.1 l.2).val
  let g₁ : D → Fin a := fun d => f₁ (owner d).1
  let g₂ : D → Fin a := fun d => f₂ (owner d).1
  let R := actualRemovedLabels owner g₁ g₂
  obtain ⟨η,_hη,hs,hrec⟩ := actualEta_hreceiver Q (actualThirdQ R z) frame owner nb y z
    base shift vel (literalKernelWeights w) same hc hd hzero
  let V₀ : Sigma L → Fin a → ℂ := fun l g =>
    if g=f₁ l.1 ∨ g=f₂ l.1 then base l+η*shift l else 0
  let V₁ : Sigma L → Fin a → ℂ := fun l g => η*vel l g
  let s : (d : D) → J d → ℂ := fun d j =>
    base (nb d j)-base (owner d)+η*(shift (nb d j)-shift (owner d))
  refine actualSixOne_grid_of_raw_pivot_receiver e Q Y z V₀ V₁ owner nb ?_ s g₁ g₂ hne hQ hs
    ?_ hPivot w h₁ h₂ hrec
  · intro d j
    funext a
    simp only [ownRadialBase,hbase d j]
  · intro d j g
    simp only [V₀,hbase d j,g₁,g₂,s]
    split_ifs <;> ring
end
end RectangularH3.FirstAxes.SixOne
