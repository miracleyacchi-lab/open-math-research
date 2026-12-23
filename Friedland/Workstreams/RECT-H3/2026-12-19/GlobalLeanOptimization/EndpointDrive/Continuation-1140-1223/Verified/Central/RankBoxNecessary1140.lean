import ScopeDirectRankBoxes0711
namespace RectangularH3.Backwards107

/-- The exact box bounds are bounds, not counts of live points.  In all
three boxes the high-deficit hypothesis rules out the low-deficit layers
and the wider-square-root budget. -/
theorem direct_box_high_deficit1140 {a b r : ℕ}
    (hb : a≤b) (hbox : DirectFiniteRankBox0711 a b r) (hd : 3*b<a*b-r) :
    13≤a ∧ b+3≤a*b-r-L a b ∧ 16≤a*b-r-L a b ∧
      5*L a b<4*(a*b-r) := by
  have ha : 13≤a := by
    rcases hbox with h|h|h
    all_goals omega
  unfold L
  omega

/-- For B/C and the wide part of A, the static-HIGHER hypothesis
E≤2L is impossible when b≥2a. -/
theorem direct_box_wide_static_budget_impossible1140 {a b r : ℕ}
    (hw : 2*a≤b) (hd : 3*b<a*b-r) :
      2*L a b<a*b-r := by
  unfold L
  omega

/-- In box C, 4a≤b ensures the same impossibility without any new
enumeration of its rank interval. -/
theorem direct_box_c_static_budget_impossible1140 {a b r : ℕ}
    (hc : 25≤a ∧ a≤47 ∧ 4*a≤b ∧ b<400*a ∧ b≤18799 ∧ r≤827155)
    (hd : 3*b<a*b-r) : 2*L a b<a*b-r :=
  direct_box_wide_static_budget_impossible1140 (by omega) hd

/-- Exact third-axis upper bound common to all three direct rank boxes.
Only the canonical top formula and E>3b are used. -/
theorem direct_box_top_axis_bound1140 {a b r : ℕ}
    (ha : 4≤a) (hb : a≤b) (hr : r<a*b) (hd : 3*b<a*b-r) :
      3*(smallRankHigh0225 a b r+L a b)<a*L a b := by
  let e:=a*b-r
  let top:=smallRankHigh0225 a b r
  have htop : top≤r*L a b/e := min_le_right _ _
  have hep : 0<e := by dsimp [e]; omega
  have hm : top*e≤r*L a b := (Nat.le_div_iff_mul_le hep).mp htop
  have hsum : e+r=a*b := Nat.sub_add_cancel (Nat.le_of_lt hr)
  have h1 : 3*b*(top+L a b)<e*(top+L a b) := by
    have hp : 0<top+L a b := by unfold L; omega
    exact Nat.mul_lt_mul_of_pos_right hd hp
  have h2 : e*(top+L a b)≤(a*b)*L a b := by
    calc
      _ = top*e+e*L a b := by ring
      _ ≤ r*L a b+e*L a b := Nat.add_le_add_right hm _
      _ = (e+r)*L a b := by ring
      _ = _ := by rw [hsum]
  have h3 : b*(3*(top+L a b))<b*(a*L a b) := by
    calc
      _ = 3*b*(top+L a b) := by ring
      _ < (a*b)*L a b := h1.trans_le h2
      _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_left h3

#print axioms direct_box_high_deficit1140
#print axioms direct_box_wide_static_budget_impossible1140
#print axioms direct_box_c_static_budget_impossible1140
#print axioms direct_box_top_axis_bound1140
end RectangularH3.Backwards107
