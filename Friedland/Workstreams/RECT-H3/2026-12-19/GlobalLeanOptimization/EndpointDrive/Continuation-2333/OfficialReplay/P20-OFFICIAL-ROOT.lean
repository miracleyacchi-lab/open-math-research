import Odd5AfterBelowTwoCut2253
import BelowThree15Grid2333
import BelowE3LiveP192333

namespace RectangularH3.Backwards107
open EarlyTransport46.BelowThree15

def belowThree15Hit2333 : Scope := fun a b c =>
  ∃ m : ℕ, 8≤m ∧ m≤10 ∧ a=15 ∧ b=2*m ∧ c=2*m+14

theorem valid_below_three15_2333 : Valid belowThree15Hit2333 := by
  rintro a b c _ ⟨m,hl,hu,rfl,rfl,rfl⟩
  let p : Fin 3 := ⟨m-8,by omega⟩
  have hp : p.val+8=m := by dsimp [p]; omega
  have hr : expected 15 (2*m) (2*m+14)=15*m+3 := by
    simpa only [hp] using below_three15_expected2333 p
  change GridSpan 15 (2*m) (2*m+14) (expected 15 (2*m) (2*m+14))
  rw [hr]
  exact grid_below_three15_2333 hl hu

abbrev scopeAfterBelowThree15_2333 := afterHit scopeAfterOdd5ShortShift2253 belowThree15Hit2333

theorem official_after_below_three15_2333 :
    H3Exact ↔ Ends scopeAfterBelowThree15_2333 :=
  official_after_odd5_short_shift2253.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_below_three15_2333)).trans all_iff_ends)

theorem below_three15_nonempty2333 :
    Strict 15 18 32 ∧ scopeAfterOdd5ShortShift2253 15 18 32 ∧
      Cap scopeAfterOdd5ShortShift2253 15 18 32 ∧ ¬scopeAfterBelowThree15_2333 15 18 32 := by
  obtain ⟨hs,hp,hc⟩ := below_e3_151832_p19_live2333
  exact ⟨hs,hp,hc,fun h => h.2.2 ⟨9,by decide,by decide,rfl,rfl,rfl⟩⟩
#print axioms valid_below_three15_2333
#print axioms official_after_below_three15_2333
#print axioms below_three15_nonempty2333
end RectangularH3.Backwards107
