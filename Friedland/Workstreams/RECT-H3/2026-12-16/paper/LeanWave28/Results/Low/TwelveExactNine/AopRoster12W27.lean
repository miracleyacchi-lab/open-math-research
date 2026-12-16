import AopGrid12W27
import TwelveEvenSixRoute23

namespace RectangularH3.SubmissionWave27
open SubmissionWave21 SubmissionWave23

abbrev twelveOld27 := after_12_12_3_6

def twelveRemainder27 : List (ℕ × ℕ) :=
  twelveOld27.filter (fun j => decide (j ∉ twelveChecked27))

theorem twelve_roster_iff27 :
    (∀ b d, (b,d) ∈ twelveOld27 → GridSpan 12 b (b+d) (expected 12 b (b+d))) ↔
    (∀ b d, (b,d) ∈ twelveRemainder27 → GridSpan 12 b (b+d) (expected 12 b (b+d))) := by
  constructor
  · intro h b d hd
    exact h b d (List.mem_filter.mp hd).1
  · intro h b d hd
    by_cases hk : (b,d) ∈ twelveChecked27
    · exact twelve_checked27 b d hk
    · exact h b d (List.mem_filter.mpr ⟨hd,decide_eq_true hk⟩)

theorem twelve_old_size27 : twelveOld27.length = 68 := by decide +kernel

theorem twelve_remainder_exact27 :
    twelveRemainder27 = [(23, 2), (30, 7), (46, 8), (49, 5), (62, 3), (69, 1), (89, 6), (120, 4), (139, 2)] := by decide +kernel

#print axioms twelve_roster_iff27
#print axioms twelve_remainder_exact27
end RectangularH3.SubmissionWave27
