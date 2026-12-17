import Lean.Elab.Tactic.Omega

namespace RectangularH3.EarlyTransport46

/-- At a negative canonical band, a strict quarter-deficit bound forces the
analytic third-gap width. No geometry or dimension search is used. -/
theorem third_negative_width_arithmetic101 {a b s E : Nat} (ha : 116 ≤ a)
    (hquarter : a * (a+b-2) < 4*E)
    (hneg : s*(a+b-2) < E)
    (hband : E < (s+1)*(a+b-2-s)) :
    6*a ≤ b ∧ 696 ≤ b := by
  let L := a+b-2
  change a*L < 4*E at hquarter
  change s*L < E at hneg
  change E < (s+1)*(L-s) at hband
  have hcap : E < (s+1)*L := Nat.lt_of_lt_of_le hband
    (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hscaled := Nat.mul_lt_mul_of_pos_left hcap (show 0 < 4 by omega)
  have hsa : a ≤ 4*s+3 := by
    by_cases hh : a ≤ 4*s+3
    · exact hh
    · have h : 4*(s+1) ≤ a := by omega
      have h' := Nat.mul_le_mul_right L h
      rw [Nat.mul_assoc 4 (s+1) L] at h'
      omega
  have hsL : s≤L := by
    by_cases h : s≤L
    · exact h
    · have hLs : L≤s := by omega
      rw [Nat.sub_eq_zero_of_le hLs,Nat.mul_zero] at hband
      omega
  have hsum : (s+1)*(L-s)+(s+1)*s = (s+1)*L := by
    rw [←Nat.mul_add, Nat.sub_add_cancel hsL]
  have hprod : (s+1)*s < L := by
    simp only [Nat.add_mul, Nat.one_mul] at hsum hband ⊢
    omega
  have hs : 29≤s := by omega
  have h7 : 7*a ≤ (s+1)*s := calc
    _ ≤ 30*s := by omega
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  exact ⟨by dsimp [L] at hprod; omega,by dsimp [L] at hprod; omega⟩

#print axioms third_negative_width_arithmetic101
end RectangularH3.EarlyTransport46
