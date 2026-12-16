import AopGrid10W27
import TenRoster23

namespace RectangularH3.SubmissionWave27
open SubmissionWave21 SubmissionWave23

abbrev tenOld27 := dropKey after_10_10_1_3_4_and_11_6 29 6

def tenRemainder27 : List (ℕ × ℕ) :=
  tenOld27.filter (fun j => decide (j ∉ tenChecked27))

theorem ten_roster_iff27 :
    (∀ b d, (b,d) ∈ tenOld27 → GridSpan 10 b (b+d) (expected 10 b (b+d))) ↔
    (∀ b d, (b,d) ∈ tenRemainder27 → GridSpan 10 b (b+d) (expected 10 b (b+d))) := by
  constructor
  · intro h b d hd
    exact h b d (List.mem_filter.mp hd).1
  · intro h b d hd
    by_cases hk : (b,d) ∈ tenChecked27
    · exact ten_checked27 b d hk
    · exact h b d (List.mem_filter.mpr ⟨hd,decide_eq_true hk⟩)

theorem ten_old_size27 : tenOld27.length = 29 := by decide +kernel

theorem ten_remainder_exact27 :
    tenRemainder27 = [(14, 2), (25, 4), (31, 7), (71, 2), (92, 5), (133, 3), (154, 1)] := by decide +kernel

#print axioms ten_roster_iff27
#print axioms ten_remainder_exact27
end RectangularH3.SubmissionWave27
