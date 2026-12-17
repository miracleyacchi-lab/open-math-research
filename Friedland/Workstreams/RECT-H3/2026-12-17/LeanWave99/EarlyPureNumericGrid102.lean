import EarlyCanonicalPurePhysical101
import EarlyPurePlanNumericBook102

/-! Numerical THIRD_GAP (1),(2) with literal cyclic owner counts.
No geometric rank or independent-row hypothesis appears. -/
namespace RectangularH3.EarlyTransport46
open scoped BigOperators

theorem grid_of_pure_numeric_transport102 {a b c r : ℕ} {J : Type} [Fintype J]
    (ha : 8 ≤ a) (M : Fin a → ℕ) (hR : (∑ i, M i)=r)
    (d : Fin a → J) (Q : J → Fin a → ℕ) (n w Smax Qmax : J → ℕ)
    (cls : ∀ j, Fin (n j) ≃ {i : Fin a // d i = j})
    (hn : ∀ j, 4 ≤ n j) (hna : ∀ j, n j ≤ a)
    (hS : ∀ j i, M (cls j i).val ≤ Smax j) (hQ : ∀ j g, Q j g ≤ Qmax j)
    (balance : ∀ j, (∑ i, M (cls j i).val) = ∑ g, Q j g)
    (hminS : ∀ j i, (((a+n j-1)/n j)+1)*(2*(w j+1)-1) ≤ M (cls j i).val)
    (hminQ : ∀ j g, 2*(2*(w j+1)-1) ≤ Q j g)
    (h₁ : ∀ j, (a+n j-1)*(2*(w j+1)-1)+(Smax j+2*Qmax j) ≤ ∑ g, Q j g)
    (h₂ : ∀ j, (a+n j-1)*(2*(w j+1)-1)+(2*Smax j+Qmax j) ≤ ∑ g, Q j g)
    (bm : ∀ g, M g ≤ b)
    (ct : ∀ g, M g + M ((finRotate a).symm g) < c)
    (full : ∀ g, b ≤ M g + M ((finRotate a).symm g))
    (weights : ∀ i, w (d i) = M i + M (finRotate a i) - b)
    (hsize : ∀ g j, 2*w j+1 ≤ c-(M g+M ((finRotate a).symm g)))
    (hK : ∀ g, (∑ j, (w j+1)*
      ((Q j g+(c-(M g+M ((finRotate a).symm g)))-1)/(c-(M g+M ((finRotate a).symm g))))) ≤ b-M g)
    (hX : ∀ g, (((b-M g)*(c-(M g+M ((finRotate a).symm g))) : ℕ) : ℤ) -
      (((∑ i, M i)-M g-M ((finRotate a).symm g) : ℕ) : ℤ) ≤
        ∑ j, (w j*Q j g : ℕ)) :
    GridSpan a b c r := by
  have hminS' (j : J) (i : Fin (n j)) :
      ((a-1)/n j+2)*(2*(w j+1)-1) ≤ M (cls j i).val := by
    have hj := hn j
    rw [← paper_sender_degree102 (by omega : 0<a) (by omega : 0<n j)]
    exact hminS j i
  obtain ⟨plan⟩ :=
    pure_cyclic_plans_of_numeric101 ha M d Q n w Smax Qmax cls hn hna
      hS hQ balance hminS' hminQ h₁ h₂
  exact grid_of_canonical_pure_physical_plan101 (by omega) M (roster_of_count102 M hR)
    d Q w plan bm ct full (pure_donor_width102 M d w bm full weights) hsize hK hX

#print axioms grid_of_pure_numeric_transport102
end RectangularH3.EarlyTransport46
