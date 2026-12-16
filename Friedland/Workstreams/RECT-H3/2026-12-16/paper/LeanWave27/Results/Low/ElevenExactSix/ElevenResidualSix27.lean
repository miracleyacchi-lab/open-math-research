import ElevenResidualC26
import SeedThin11_13_15Certification

namespace RectangularH3.SubmissionWave27
open SubmissionWave26

def elevenSix27 : List (ℕ × ℕ) := [(80,2),(114,4),(137,2),(240,6),(351,4),(418,2)]

theorem eleven_six_iff27 :
    (∀ b d, (b,d) ∈ elevenPriorLite26 → GridSpan 11 b (b+d) (expected 11 b (b+d))) ↔
    (∀ b d, (b,d) ∈ elevenSix27 → GridSpan 11 b (b+d) (expected 11 b (b+d))) := by
  rw [eleven_seven_iff26, eleven_seven_exact26]
  constructor
  · exact fun h b d hd => h b d (List.mem_cons_of_mem _ hd)
  · intro h b d hd
    rcases List.mem_cons.mp hd with he|ht
    · rcases Prod.mk.inj he with ⟨rfl,rfl⟩
      exact QuotientBinary.seed_11_13_15
    · exact h b d ht

#print axioms eleven_six_iff27
end RectangularH3.SubmissionWave27
