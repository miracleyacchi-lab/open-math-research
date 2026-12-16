import ProductLower40
import BalancedWindow40

/-! A balanced, all-offset route through a canonical mixed record.
The label need not be equivariantly selected. Instead the upper
estimate is simultaneous at every label and the lower estimate is
chosen only after all opens have been intersected. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {a b c H M q p v e K g : ℕ}

theorem mixed_impossible40 (hs : Strict a b c) (hf : ¬SpanAt a b c)
    (hc : 3*L a b≤c) (hq : 16≤q)
    (hlo : q*L a b≤deficit a b c) (he : deficit a b c < (q+1)*L a b)
    (hneg : deficit a b c ≤ (q+1)*(L a b+1-(q+1)))
    (hj : JointGenuine36 a b c H M) (h : SharpWindow33 a b c H M)
    (s : MixedWindow40 a b c H M p v e K g) : False := by
  refine joint_demand49 hs hf hj h s.owners s.horizontal s.vertical s.seats
    s.outside s.thickness s.height ?_ ?_
  · intro δ hδ
    exact negative_fraction38 hq hc (Nat.add_sub_of_le h.1.2.2.2.2.1) (ceil_scale38 hs he)
      (negative_height38 hs hc hq hlo hneg hj.basic h.1) hδ
  · exact fun u hu i hi => mixed_bound40 u hu i hi s.gate s.records s.cost

theorem balanced_grid40 (hs : Strict a b c) (hq : 800≤q)
    (ha : 1000*q≤a) (hb : b≤2*a)
    (hlo : q*L a b ≤ deficit a b c) (hneg : deficit a b c ≤ (q+1)*(L a b+1-(q+1))) :
    GridSpan a b c (expected a b c) := by
  have hab := hs.ordered₁
  have ht : 0<L a b ∧ L a b≤2*b := by unfold L;omega
  have he : deficit a b c < (q+1)*L a b :=
    hneg.trans_lt (Nat.mul_lt_mul_of_pos_left (show L a b+1-(q+1)<L a b by omega) (by omega))
  have hr : expected a b c+deficit a b c=a*b :=
    Nat.add_sub_of_le (expected_pos_lt_product hs).2.le
  have hc := scale_sign40 hq ha ht.1 ht.2 hr he (slack34 hs)
  apply grid_of_complex
  by_contra hf
  obtain ⟨H,M,hj,h⟩ := charged_sharp36 hs (by omega) hf
  exact mixed_impossible40 hs hf (by omega) (by omega) hlo he hneg hj h
    (balanced_window40 hs hf hq ha hb hc hlo he hneg hj h)

theorem tall_layers40 (hs : Strict a b c) (hq : 3000≤q) (hb : b≤2*a)
    (hlo : q*L a b ≤ deficit a b c) (hneg : deficit a b c ≤ (q+1)*(L a b+1-(q+1))) :
    GridSpan a b c (expected a b c) := by
  have ha := hs.first
  have ht : 0<L a b ∧ L a b≤3*a := by unfold L;omega
  have hq₀ : q≤L a b := by
    by_contra! hn
    rw [Nat.sub_eq_zero_of_le (by omega : L a b+1≤q+1),Nat.mul_zero] at hneg
    have h₀ : 0<q*L a b := Nat.mul_pos (by omega) ht.1
    omega
  have hsq : q*q+q ≤ L a b := by
    have h₀ := congrArg (fun x : ℕ => (q+1)*x) (Nat.sub_add_cancel
      (show q+1≤L a b+1 by omega))
    linarith only [h₀,hlo,hneg]
  have h₁ := Nat.mul_le_mul_right q hq
  exact balanced_grid40 hs (by omega) (by omega) hb hlo hneg

#print axioms mixed_impossible40
#print axioms balanced_grid40
#print axioms tall_layers40
end
end RectangularH3.FortyEight
