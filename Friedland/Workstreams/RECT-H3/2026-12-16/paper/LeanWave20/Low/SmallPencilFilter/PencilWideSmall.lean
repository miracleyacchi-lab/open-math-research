import PencilWideGate
import Wave20Small

namespace RectangularH3.ShortPencil.Wide
open SubmissionWave14 SubmissionWave15 SubmissionWave16 SubmissionWave17 SubmissionWave18
  SubmissionWave19 SubmissionWave20

def remaining (a : ℕ) (l : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  l.filter (fun j => decide (¬ Certified a j.1 (j.1+j.2)))

theorem seed_iff (a : ℕ) (l : List (ℕ × ℕ)) :
    SeedList a l ↔ SeedList a (remaining a l) := by
  constructor
  · intro h b u hm
    exact h b u (List.mem_filter.mp hm).1
  · intro h b u hm
    by_cases hp : Certified a b (b+u)
    · exact certified_grid hp
    · exact h b u (List.mem_filter.mpr ⟨hm,decide_eq_true hp⟩)

structure SmallRemaining : Prop where
  s39 : ShortSeed39
  s70 : ShortSeed70
  s8 : ShortEightAfterEight
  s9 : SeedList 9 (remaining 9 remaining9)
  s10 : SeedList 10 (remaining 10 remaining10)
  s11 : SeedList 11 ShortBands.remaining_11_11_19
  s12 : SeedList 12 (remaining 12 residual12)

theorem small_iff : SmallRemaining20 ↔ SmallRemaining := by
  constructor
  · intro h
    exact ⟨h.s39,h.s70,h.s8,(seed_iff _ _).mp h.s9,(seed_iff _ _).mp h.s10,
      h.s11,(seed_iff _ _).mp h.s12⟩
  · intro h
    exact ⟨h.s39,h.s70,h.s8,(seed_iff _ _).mpr h.s9,(seed_iff _ _).mpr h.s10,
      h.s11,(seed_iff _ _).mpr h.s12⟩

set_option maxHeartbeats 2400000 in
theorem seed_counts :
    (remaining 9 remaining9).length=10 ∧ (remaining 10 remaining10).length=34 ∧
    (remaining 11 ShortBands.remaining_11_11_19).length=58 ∧
    (remaining 12 residual12).length=70 := by decide +kernel

#print axioms seed_iff
#print axioms small_iff
#print axioms seed_counts
end RectangularH3.ShortPencil.Wide
