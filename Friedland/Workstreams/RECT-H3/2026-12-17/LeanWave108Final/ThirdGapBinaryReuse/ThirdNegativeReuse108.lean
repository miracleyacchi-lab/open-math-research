import ThirdGate107
import ThirdRunGrid107
import BinaryThird9919108

namespace RectangularH3.EarlyTransport46
open ThirdSegment107

/-- Exactly checked compact-row witnesses plus the old pinned binary
point, with no additional donor certificate. -/
def NegativeKnown108 (a b : Nat) : Prop :=
  covers a b = true ∨ (a = 9 ∧ b = 9)

theorem negative_known_grid108 {a b : Nat} (h : NegativeKnown108 a b) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  rcases h with h|⟨rfl,rfl⟩
  · exact catalog_grid h
  · exact Binary.grid_third_9_9_108

/-- This binary point was genuinely on the negative remainder,
not in the interval catalog, and so can be removed exactly once. -/
theorem binary_negative_fresh108 :
    ThirdNegative107 9 9 2 ∧ covers 9 9 = false := by
  refine ⟨?_,by decide +kernel⟩
  unfold ThirdNegative107 ThirdBase107 ThirdFourFixture105
  decide

/-- Only the exact negative callback is replaced here; the positive
thin problem is kept separate. -/
def ThirdNegativeAfter108 (a b s : Nat) : Prop :=
  ThirdNegative107 a b s ∧ ¬NegativeKnown108 a b

theorem third_gap_without_old_known108 {a b : Nat} (ha : 4≤a) (hab : a≤b)
    (thin : ∀ s, ThirdThin107 a b s →
      GridSpan a b (a+b+1) (expected a b (a+b+1)))
    (neg : ∀ s, ThirdNegativeAfter108 a b s →
      GridSpan a b (a+b+1) (expected a b (a+b+1))) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) :=
  third_gap_filtered107 ha hab NegativeKnown108 negative_known_grid108 thin
    (fun s h hn => neg s ⟨h,hn⟩)

#print axioms negative_known_grid108
#print axioms binary_negative_fresh108
#print axioms third_gap_without_old_known108
end RectangularH3.EarlyTransport46

namespace RectangularH3.Backwards107
open EarlyTransport46

/-- Integrates the unconditional catalog/binary exclusions into the
exact scopes without re-proving prior field signatures. -/
theorem all_after_old_known108 {P K : Scope} (m : Middle) (w : Archive K) :
    All P ↔ OpenCells (afterHit P (fun a b c =>
      thirdResolved NegativeKnown108 a b c ∨ historical K a b c)) :=
  all_after_third m w negative_known_grid108

#print axioms all_after_old_known108
end RectangularH3.Backwards107
