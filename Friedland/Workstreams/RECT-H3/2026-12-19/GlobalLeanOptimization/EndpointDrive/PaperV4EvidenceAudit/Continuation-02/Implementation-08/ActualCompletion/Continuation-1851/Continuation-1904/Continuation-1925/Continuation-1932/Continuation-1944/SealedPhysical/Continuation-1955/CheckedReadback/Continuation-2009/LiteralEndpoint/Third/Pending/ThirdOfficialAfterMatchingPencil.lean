import ThirdOfficialAfterRestored387Matching
import PencilWideGate
namespace RectangularH3.Backwards107
open EarlyTransport46
def thirdPencilHitNext : Scope :=
  fun a b c => c = a+b+1 ∧ ShortPencil.Wide.Certified a b c
theorem thirdPencilHit_valid_next : Valid thirdPencilHitNext := by
  intro a b c _ hh
  exact ShortPencil.Wide.certified_grid hh.2
theorem official_after_387_matching_pencil_ends_next :
    H3Exact ↔ Ends (afterHit
      (afterHit (afterHit full finiteNegative387HitNext) thirdMatchingResidueHitNext)
      thirdPencilHitNext) :=
  official_after_finite_negative_387_and_matching_ends_next.trans
    ((all_iff_ends.symm.trans (afterHit_iff thirdPencilHit_valid_next)).trans all_iff_ends)
theorem third_pencil_24_89_actual_next : GridSpan 24 89 114 (expected 24 89 114) :=
  ShortPencil.Wide.certified_grid (by decide +kernel)

theorem remaining_third_matching_D_next {P : Scope} {a b : ℕ} (ha : 4 ≤ a)
    (h : afterHit P thirdMatchingResidueHitNext a b (a+b+1)) :
    let D := 2*a+2*b-1
    3 ≤ a*b % D ∧ a*b % D+2 ≤ D := by
  have e : (a+b-2)+(a+b+1) = 2*a+2*b-1 := by omega
  simpa only [e] using remaining_third_matching_residue_next h
end RectangularH3.Backwards107
