import AxisGraphCoverage

/-! Exact optimal integer packing criterion, including the rounding slack. -/
namespace RectangularH3.AxisGraph
variable {a b c d l R : ℕ}

theorem budget (hs : Strict a b c) (hd : 0 < d) (hE : deficit a b c = L a b+d) :
    c ≤ expected a b c ∧ (L a b+d)*c ≤ expected a b c * L a b := by
  have ha := hs.first
  have hN : a*b = expected a b c + (L a b+d) := by unfold deficit at hE; omega
  have hden : a+b+c-2 = L a b+c := by unfold L; omega
  have hp : a*b*c ≤ (L a b+c)*expected a b c := by
    apply (_root_.ceilDiv_le_iff_le_mul (show 0 < L a b+c by unfold L; omega)).mp
    rw [← hden]
    exact le_rfl
  rw [hN, Nat.add_mul (expected a b c), Nat.add_mul (L a b) c, Nat.mul_comm c,
    Nat.mul_comm (L a b) (expected a b c)] at hp
  have hb : (L a b+d)*c ≤ expected a b c * L a b := by omega
  refine ⟨?_,hb⟩
  by_contra! h
  have hh := Nat.mul_le_mul_right (L a b) h.le
  rw [Nat.add_mul, Nat.mul_comm (L a b) c] at hb
  have hd' := Nat.mul_pos hd (show 0<c by have := hs.ordered₂; omega)
  omega

theorem integral_iff (hd : 0 < d) (hc : c ≤ R) (hb : (l+d)*c ≤ R*l) :
    (∃ q, 2 ≤ q ∧ d*q ≤ l ∧ c ≤ (R-c)*q) ↔
      2*d ≤ l ∧ (R-c)*(l%d) ≤ R*l - (l+d)*c := by
  have hq : 2 ≤ l/d ↔ 2*d ≤ l := Nat.le_div_iff_mul_le hd
  have hu : (∃ q, 2 ≤ q ∧ d*q ≤ l ∧ c ≤ (R-c)*q) ↔
      2 ≤ l/d ∧ c ≤ (R-c)*(l/d) := by
    constructor
    · rintro ⟨q,h2,hl,he⟩
      have ht : q ≤ l/d := (Nat.le_div_iff_mul_le hd).mpr (by rwa [Nat.mul_comm])
      exact ⟨h2.trans ht, he.trans (Nat.mul_le_mul_left _ ht)⟩
    · rintro ⟨h2,he⟩
      exact ⟨_,h2,Nat.mul_div_le l d,he⟩
  rw [hu,hq]
  have hs : (R-c)*(l%d) + d*((R-c)*(l/d)) + (l+d)*c = R*l + d*c := by
    calc
      _ = (R-c)*(l%d + d*(l/d)) + c*l + d*c := by ring
      _ = (R-c+c)*l + d*c := by rw [Nat.mod_add_div, Nat.add_mul (R-c)]
      _ = _ := by rw [Nat.sub_add_cancel hc]
  have hm : c ≤ (R-c)*(l/d) ↔ d*c ≤ d*((R-c)*(l/d)) :=
    (Nat.mul_le_mul_left_iff hd).symm
  rw [hm]
  omega

theorem strict_remainder (hs : Strict a b c) (hd : 3 ≤ d)
    (hE : deficit a b c = L a b+d) (hw : 2*d ≤ L a b)
    (hσ : (expected a b c-c)*(L a b%d) ≤ expected a b c*L a b - deficit a b c*c) :
    GridSpan a b c (expected a b c) := by
  rw [hE] at hσ
  obtain ⟨hc,hb⟩ := budget hs (by omega : 0<d) hE
  obtain ⟨q,hq,hL,hcost⟩ := (integral_iff (by omega : 0<d) hc hb).mpr ⟨hw,hσ⟩
  exact strict_grid hs hd hE hq hL hcost

theorem strict_dvd (hs : Strict a b c) (hd : 3 ≤ d)
    (hE : deficit a b c = L a b+d) (hlt : d < L a b) (hdiv : d ∣ L a b) :
    GridSpan a b c (expected a b c) := by
  have h2 : 2*d ≤ L a b := by
    obtain ⟨k,hk⟩ := hdiv
    have h : 2 ≤ k := by
      by_contra! h
      have hh := Nat.mul_le_mul_left d (show k ≤ 1 by omega)
      rw [mul_one] at hh
      omega
    rw [hk,mul_comm 2 d]
    exact Nat.mul_le_mul_left d h
  exact strict_remainder hs hd hE h2 (by rw [Nat.mod_eq_zero_of_dvd hdiv,mul_zero]; omega)

#print axioms integral_iff
#print axioms strict_remainder
#print axioms strict_dvd
end RectangularH3.AxisGraph
