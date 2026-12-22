import X2InitialOwnerSlopes1818

namespace RectangularH3.X2
open Matrix MvPolynomial Module LinearMap Submodule
open scoped BigOperators

variable {G J₀ J : Type} 
variable {B Q T : G → Type}
  [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]

variable {b r : ℕ}
local notation "F" => Site0203 B Q T

/-- Dimensions used by the original (77) jointly fix the actual Next and
Out head sizes, including unused original-label slots. -/
theorem x2_original_head_budget2033
    (next out : G → G) (m : G → ℕ)
    (hPair : ∀u v : G,u ≠ v → b ≤ m u + m v)
    (hn : ∀u,u ≠ next u) (ho : ∀u,u ≠ out u)
    (hTriple : ∀u,m u + m (next u) + m (out u) ≤ 2*b)
    (W WP : ∀u,Submodule ℂ (F u → ℂ)) (star : ∀u,Q u ⊕ T u) :
    let s := x2InitialOwnerSlope1818 (B:=B) (Q:=Q) (T:=T)
    let D0 := fun u => markedPhysicalDiagonal1352 (s u) 0
    let Ds := fun u => markedPhysicalDiagonal1352 (s u) (s u (.inr (star u)))
    let o := fun u => m u + m (out u) - b
    (∀u,m u + m (next u) - b = finrank ℂ (W u)) →
    (∀u,finrank ℂ (WP u) ≤ o u) →
    (∀u,finrank ℂ (W u) + o u ≤ m u) ∧
    (∀u,finrank ℂ ((W u).map (D0 u)) + o u ≤ m u) ∧
    (∀u,finrank ℂ ((W u).map (Ds u)) + o u ≤ m u) ∧
    (∀u,finrank ℂ ((WP u).map (Ds u)) ≤ o u) ∧
    (∀u,Fintype.card (Fin (finrank ℂ (W u))) = m u + m (next u) - b) ∧
    (∀u,Fintype.card (Fin (finrank ℂ (WP u)) ⊕
      Fin (o u - Fintype.card (Fin (finrank ℂ (WP u))))) = o u) := by
  intro s D0 Ds o hN hWPcap
  obtain ⟨_,_,_,hD0,hDs⟩ := x2_initial_owner_slope_guards1818 (B:=B) (Q:=Q) (T:=T) star
  have hWL (u : G) : finrank ℂ (W u) + o u ≤ m u := by
    have h₁ := hPair u (next u) (hn u)
    have h₂ := hPair u (out u) (ho u)
    have h₃ := hTriple u
    change finrank ℂ (W u) + (m u + m (out u) - b) ≤ m u
    rw [← hN u]
    omega
  have h0L (u : G) : finrank ℂ ((W u).map (D0 u)) + o u ≤ m u := by
    rw [← (Submodule.equivMapOfInjective (D0 u) (hD0 u) (W u)).finrank_eq]
    exact hWL u
  have hstarL (u : G) : finrank ℂ ((W u).map (Ds u)) + o u ≤ m u := by
    rw [← (Submodule.equivMapOfInjective (Ds u) (hDs u) (W u)).finrank_eq]
    exact hWL u
  have hmS (u : G) : finrank ℂ ((WP u).map (Ds u)) ≤ o u := by
    rw [← (Submodule.equivMapOfInjective (Ds u) (hDs u) (WP u)).finrank_eq]
    exact hWPcap u
  have ha (u : G) : Fintype.card (Fin (finrank ℂ (W u))) = m u + m (next u) - b := by
    rw [Fintype.card_fin,hN u]
  have hOut (u : G) : Fintype.card (Fin (finrank ℂ (WP u)) ⊕ Fin (o u - Fintype.card (Fin (finrank ℂ (WP u))))) = m u + m (out u) - b := by
    rw [Fintype.card_sum]
    change Fintype.card (Fin (finrank ℂ (WP u))) +
      Fintype.card (Fin (o u - Fintype.card (Fin (finrank ℂ (WP u))))) = o u
    simp only [Fintype.card_fin]
    have hz := hWPcap u
    omega
  exact ⟨hWL,h0L,hstarL,hmS,ha,hOut⟩

#print axioms x2_original_head_budget2033
end RectangularH3.X2
