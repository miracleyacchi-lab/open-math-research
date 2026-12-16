import ElevenResidualAop26
import AopGrid11C

namespace RectangularH3.SubmissionWave26

def elevenTail26 (l : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  l.filter (fun x => decide (x ∉ elevenCheckedC))

theorem eleven_tail26 (l : List (ℕ × ℕ)) :
    (∀ b d, (b,d) ∈ l → GridSpan 11 b (b+d) (expected 11 b (b+d))) ↔
    (∀ b d, (b,d) ∈ elevenTail26 l → GridSpan 11 b (b+d) (expected 11 b (b+d))) := by
  constructor
  · intro h b d hd
    exact h b d (List.mem_filter.mp hd).1
  · intro h b d hd
    by_cases hKnown : (b,d) ∈ elevenCheckedC
    · exact eleven_checkedC b d hKnown
    · exact h b d (List.mem_filter.mpr ⟨hd,decide_eq_true hKnown⟩)

def elevenSeven26 := elevenTail26 (elevenNext26 elevenPriorLite26)

theorem eleven_seven_exact26 :
    elevenSeven26 = [(13,2),(80,2),(114,4),(137,2),(240,6),(351,4),(418,2)] :=
  by decide +kernel

theorem eleven_seven_iff26 :
    (∀ b d, (b,d) ∈ elevenPriorLite26 → GridSpan 11 b (b+d) (expected 11 b (b+d))) ↔
    (∀ b d, (b,d) ∈ elevenSeven26 → GridSpan 11 b (b+d) (expected 11 b (b+d))) :=
  (eleven_filter26 elevenPriorLite26).trans (eleven_tail26 (elevenNext26 elevenPriorLite26))

#print axioms eleven_seven_exact26
#print axioms eleven_seven_iff26
end RectangularH3.SubmissionWave26
