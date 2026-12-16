import MatchingCases

namespace RectangularH3.Boundary.Matching

/-- At perfect rank the sliced matching budget has no slack: a
successful uniform plan consumes every label. This constrains this
construction only, not the original H3 theorem. -/
theorem perfect_lanes {a b c r t : ℕ} (hc : 0<c) (hL : 0<L a b)
    (hP : r*(L a b+c)=a*b*c)
    (hs : c*t≤r) (hB : a*b≤r+t*L a b) :
    c*t=r ∧ a*b=r+t*L a b := by
  rw [Nat.mul_add] at hP
  have q := Nat.mul_le_mul_right c hB
  rw [Nat.add_mul,show t*L a b*c=(c*t)*L a b by ring] at q
  have h : r*L a b≤(c*t)*L a b := by omega
  have h' : r≤c*t := Nat.le_of_mul_le_mul_right h hL
  have he : c*t=r := le_antisymm hs h'
  rw [he] at q
  have hh : (r+t*L a b)*c=a*b*c := by
    rw [Nat.add_mul,show t*L a b*c=(c*t)*L a b by ring,he]
    omega
  exact ⟨he,(Nat.eq_of_mul_eq_mul_right hc hh).symm⟩

theorem perfect_gate_iff {a b c r : ℕ} (hc : 0<c) (hL : 0<L a b)
    (hP : r*(L a b+c)=a*b*c) :
    Gate a b c r ↔ ∃ t, r=c*t ∧ 2*t≤a ∧ 2*t≤b := by
  rw [gate_iff_exists hc]
  constructor
  · rintro ⟨t,ha,hb,hs,hB⟩
    have ⟨h,_⟩ := perfect_lanes hc hL hP hs hB
    exact ⟨t,h.symm,ha,hb⟩
  · rintro ⟨t,rfl,ha,hb⟩
    refine ⟨t,ha,hb,le_rfl,?_⟩
    have H : (c*t+t*L a b)*c=a*b*c := calc
      _ = (c*t)*(L a b+c) := by ring
      _ = _ := hP
    exact (Nat.eq_of_mul_eq_mul_right hc H).ge

theorem first_perfect_seed_not_matching : ¬ Covers 7 39 40 := by
  unfold Covers Gate maxOwners L expected
  decide

theorem second_perfect_seed_not_matching : ¬ Covers 7 70 72 := by
  unfold Covers Gate maxOwners L expected
  decide

#print axioms perfect_gate_iff
#print axioms first_perfect_seed_not_matching
#print axioms second_perfect_seed_not_matching
end RectangularH3.Boundary.Matching
