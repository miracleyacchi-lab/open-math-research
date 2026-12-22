import SmallDeficitMatching0258

namespace RectangularH3.Backwards107
open scoped Nat

/-- On the literal strict rectangle the least necessary matching owner
    count automatically fits both axes if the actual mark count fits. -/
theorem matching_gate_minimal_owners0258 {a b c : Nat} (hs : Strict a b c) :
    let t := deficit a b c ⌈/⌉ L a b
    Boundary.Matching.Gate a b c (expected a b c) ↔ c*t≤expected a b c := by
  let r := expected a b c
  let e := deficit a b c
  let l := L a b
  let t := e ⌈/⌉ l
  have hr : 0<r ∧ r<a*b := strict_rank_range0143 hs
  have he : e+r=a*b := by dsimp[e,deficit]; omega
  have hb := hs.ordered₁
  have hl : b≤l := by dsimp[l]; unfold L; have := hs.first; omega
  have hl' : 0<l := by have := hs.first; omega
  have hbc := hs.ordered₂
  have hc' : 0<c := by omega
  have hceil (n : Nat) : t≤n ↔ e≤l*n := _root_.ceilDiv_le_iff_le_mul hl'
  have ht : 0<t := by
    by_contra! h
    have hc0 := (hceil 0).mp h
    rw [mul_zero] at hc0
    omega
  have hSmall : (t-1)*l<e := by
    apply Nat.lt_of_not_ge
    intro h
    rw [Nat.mul_comm] at h
    have := (hceil (t-1)).mpr h
    omega
  have hLarge : e≤t*l := by simpa only [Nat.mul_comm l t] using (hceil t).mp le_rfl
  change Boundary.Matching.Gate a b c r ↔ c*t≤r
  rw [Boundary.Matching.gate_iff_exists hc']
  constructor
  · rintro ⟨s,_,_,hS,hB⟩
    have htS : t≤s := (hceil s).mpr (by rw [Nat.mul_comm l s]; change a*b≤r+s*l at hB; omega)
    exact (Nat.mul_le_mul_left c htS).trans hS
  · intro hMark
    have hFit : 2*t≤a := by
      by_contra! h
      have hab : a*b≤(2*t-1)*b := Nat.mul_le_mul_right _ (by omega)
      have hEq : (2*t-1)*b=(t-1)*b+t*b := by
        rw [←Nat.add_mul]; congr 1; omega
      have hStep : (t-1)*b≤(t-1)*l := Nat.mul_le_mul_left _ hl
      have hCT : t*b≤c*t := by rw [Nat.mul_comm c t]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    exact ⟨t,hFit,hFit.trans hb,hMark,by change a*b≤r+t*l; omega⟩

theorem matching_hit_minimal_owners0258 {a b c : Nat} (hs : Strict a b c)
    (h : c*(deficit a b c ⌈/⌉ L a b)≤expected a b c) : allBoundaryMatchingHit0702 a b c :=
  Or.inl ((matching_gate_minimal_owners0258 hs).mpr h)

theorem grid_of_minimal_owners0258 {a b c : Nat} (hs : Strict a b c)
    (h : c*(deficit a b c ⌈/⌉ L a b)≤expected a b c) :
    GridSpan a b c (expected a b c) :=
  all_boundary_matching_valid_0702 hs (matching_hit_minimal_owners0258 hs h)

#print axioms matching_gate_minimal_owners0258
#print axioms matching_hit_minimal_owners0258
#print axioms grid_of_minimal_owners0258
end RectangularH3.Backwards107
