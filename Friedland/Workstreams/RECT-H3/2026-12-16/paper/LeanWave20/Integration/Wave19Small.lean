import Wave18TenShort
import Wave19Nine
import WidthFrom10_12_18

namespace RectangularH3.SubmissionWave19
open SubmissionWave14 SubmissionWave15 SubmissionWave16 SubmissionWave17 SubmissionWave18

def remaining10 := ShortBands.remaining_10_10_17.filter (fun j => decide (j≠(12,6)))

theorem ten_two_exact : SeedList 10 ShortBands.remaining_10_10_17 ↔ SeedList 10 remaining10 := by
  constructor
  · intro h b u hm
    exact h b u (List.mem_filter.mp hm).1
  · intro h b u hm
    by_cases hkey : (b,u)=(12,6)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hkey
      exact QuotientBinary.seed_10_12_18
    · exact h b u (List.mem_filter.mpr ⟨hm,decide_eq_true hkey⟩)

theorem remaining10_count : remaining10.length=40 := by decide +kernel

structure SmallRemaining : Prop where
  s39 : ShortSeed39
  s70 : ShortSeed70
  s8 : ShortEightAfterEight
  s9 : SeedList 9 remaining9
  s10 : SeedList 10 remaining10
  s11 : SeedList 11 residual11
  s12 : SeedList 12 residual12

theorem small_exact : SmallShort ↔ SmallRemaining := by
  rw [short_ten_exact]
  constructor
  · intro h
    exact ⟨h.s39,h.s70,h.s8,nine18_exact.mp h.s9,ten_two_exact.mp h.s10,h.s11,h.s12⟩
  · intro h
    exact ⟨h.s39,h.s70,h.s8,nine18_exact.mpr h.s9,ten_two_exact.mpr h.s10,h.s11,h.s12⟩

#print axioms ten_two_exact
#print axioms remaining10_count
#print axioms small_exact
end RectangularH3.SubmissionWave19
