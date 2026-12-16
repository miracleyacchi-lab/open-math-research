import DoubleSelector31
import DoubleBreak31

namespace RectangularH3.ShortPencil.Steiner.Directed

/-- Genuine unbounded strict family not paid for by the preceding
geometric selector, in any orientation. No assertion about unrelated
methods is made. -/
theorem long_gain31 {a b c : ℕ} (ha : 11≤a) (ha3 : a%3=2)
    (hb : b=2*a+1) (hc : c=3*a+4) :
    4≤a ∧ a≤b ∧ b<c ∧ c<(a-1)*(b-1) ∧ L a b<c ∧
    ¬Certified30 a b c ∧ Certified31 a b c ∧ GridSpan a b c (expected a b c) := by
  have upper : c<(a-1)*(b-1) := by
    have m := Nat.mul_le_mul_right (b-1) (show 2≤a-1 by omega)
    omega
  have he : 3*(a*b)=a*(L a b+c) := by
    rw [show L a b+c=3*b by unfold L;omega];ring
  have hL : L a b<c := by unfold L;omega
  exact ⟨by omega,by omega,by omega,upper,hL,diagonal_break ha ha3 hb hc,
    aligned31 (by omega) hL (by omega : 3≤a) le_rfl he⟩

#print axioms long_gain31
end RectangularH3.ShortPencil.Steiner.Directed
