import Wave14NearThree
import RectFirstGap

namespace RectangularH3.SubmissionWave14

def FourNearCovered (a b c : ℕ) : Prop := a = 4 ∧ c = b+3 ∧ b%3 ≠ 1

theorem grid_four_near_covered {a b c : ℕ} (hs : Strict a b c)
    (h : FourNearCovered a b c) : GridSpan a b c (expected a b c) := by
  obtain ⟨rfl,rfl,hm⟩ := h
  by_cases h0 : b%3=0
  · exact grid_four_near_three hs ⟨rfl,rfl,Nat.dvd_of_mod_eq_zero h0⟩
  · let q := b/3
    have hb : b = 3*q+2 := by dsimp [q]; omega
    have h := hs.ordered₁
    rw [four_gap_rank (by omega),hb]
    exact OneSided.b_mod_two_first_gap q

#print axioms grid_four_near_covered
end RectangularH3.SubmissionWave14
