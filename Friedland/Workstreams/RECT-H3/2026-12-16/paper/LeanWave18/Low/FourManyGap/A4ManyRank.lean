import A4ManyAnchor
import Mathlib.Tactic.Linarith

namespace RectangularH3.OneSided.Many
open scoped Nat
noncomputable section

/-- This regime is intrinsic: it is exactly the range in which 2b+m
is the critical rank at c=b+m+2. -/
theorem long_rank_iff (b m : ℕ) (hb : 4 ≤ b) :
    expected 4 b (b+m+2) = 2*b+m ↔ m*(m+4)<2*b+m+4 := by
  unfold expected
  have den : 4+b+(b+m+2)-2 = 2*b+m+4 := by omega
  rw [den]
  have hpos : 0 < 2*b+m+4 := by omega
  have hi : 4*b*(b+m+2) ≤ (2*b+m+4)*(2*b+m) := by nlinarith
  have hA := (_root_.ceilDiv_le_iff_le_mul hpos).mpr hi
  obtain ⟨r,hr⟩ : ∃ r : ℕ, 2*b+m=r+1 := ⟨2*b+m-1,by omega⟩
  have eq : (2*b+m+4)*(2*b+m) = 4*b*(b+m+2) + m*(m+4) := by ring
  have hh : (2*b+m+4)*r+(2*b+m+4) = 4*b*(b+m+2) + m*(m+4) := by
    conv_lhs => rw [←mul_add_one,←hr]
    exact eq
  constructor
  · intro hf
    have ht : ¬ 4*b*(b+m+2) ≤ (2*b+m+4)*r := by
      intro h
      have := (_root_.ceilDiv_le_iff_le_mul hpos).mpr h
      omega
    omega
  · intro hf
    have ht : ¬ (4*b*(b+m+2)) ⌈/⌉ (2*b+m+4) ≤ r := by
      intro h
      have := (_root_.ceilDiv_le_iff_le_mul hpos).mp h
      omega
    omega

theorem room {m n : ℕ} (hn : 0<n) (h : m*(m+4)<2*((m+2)*n)+m+4) : m ≤ 2*n := by
  by_contra! hh
  have he : 2*n+1 ≤ m := hh
  have hs := Nat.mul_le_mul_right (m+2) he
  nlinarith

#print axioms long_rank_iff
#print axioms room
end
end RectangularH3.OneSided.Many
