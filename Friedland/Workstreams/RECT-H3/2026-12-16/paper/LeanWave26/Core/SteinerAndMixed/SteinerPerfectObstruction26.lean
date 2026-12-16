import AllSteinerGate26

namespace RectangularH3.ShortPencil.Steiner

/-- At a perfect rank, a homogeneous Steiner pencil must spend *exactly*
the global owner budget. A positive remainder cannot be padded away. -/
theorem necessary_perfect_head {a b c r : ℕ} (hL : 0<L a b)
    (hr : (L a b+c)*r=a*b*c) (h : AllSteinerGate a b c r) :
    ∃ t, t≤a ∧ t≤b ∧ c*t=3*r ∧ c%3=0 := by
  obtain ⟨t,ht,ha,hb,hm,hc⟩ := all_steiner_gate_iff.mp h
  have hle : c*t≤3*r := by
    calc
      _ ≤ (3*catalogSlices c)*t := Nat.mul_le_mul_right _ (by unfold catalogSlices; omega)
      _ = 3*(catalogSlices c*t) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hm
  have hge : 3*r≤c*t := by
    apply Nat.le_of_mul_le_mul_right _ hL
    have h' := Nat.mul_le_mul_right c hc
    have he : 3*(a*b)*c = 3*r*c+(3*r)*L a b := by
      calc
        _ = 3*(a*b*c) := by ring
        _ = _ := by rw [←hr]; ring
    rw [he,show (3*r+t*L a b)*c=3*r*c+(c*t)*L a b by ring] at h'
    omega
  have heq := le_antisymm hle hge
  have hc' : c%3=0 := by
    by_contra! hfalse
    have hlt : c<3*catalogSlices c := by unfold catalogSlices; omega
    have H := (Nat.mul_lt_mul_of_pos_right hlt (by have := ht.1; omega : 0<t)).trans_le
      (show (3*catalogSlices c)*t≤3*r by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hm)
    omega
  exact ⟨t,ha,hb,heq,hc'⟩

#print axioms necessary_perfect_head
end RectangularH3.ShortPencil.Steiner
