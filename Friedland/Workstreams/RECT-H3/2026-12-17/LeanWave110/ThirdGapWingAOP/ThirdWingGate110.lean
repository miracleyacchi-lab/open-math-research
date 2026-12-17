import WingAOP125110
import SplitGridBatch27
import ThirdUnified109

namespace RectangularH3.EarlyTransport46
open Backwards107 SplitBatch27

/-- Reach the actual historical grid witnesses. There is no new
geometric assumption and no independent per-format rank verification. -/
def WingAOPHit110 (a b : Nat) : Prop :=
  wing a b ∧ a+32*b+4096*(a+b+1) ∈ wingAOPKeys110

theorem wing_aop_grid110 {a b : Nat} (h : WingAOPHit110 a b) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  obtain ⟨hw,hk⟩ := h
  exact wingAOPArchive110.key (Nat.lt_of_le_of_lt hw.2.1 (by decide))
    (Nat.lt_of_le_of_lt hw.2.2.2 (by decide)) hk

def ThirdWingUnifiedHit110 (a b : Nat) : Prop :=
  ThirdUnifiedHit109 a b ∨ WingAOPHit110 a b

theorem third_wing_unified_grid110 {a b : Nat} (h : ThirdWingUnifiedHit110 a b) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) :=
  h.elim known_unified_grid109 wing_aop_grid110

/-- Use the real new finite proof gate while leaving the positive
thin geometry separate. -/
theorem third_gap_after_wing_aop110 {a b : Nat} (ha : 4≤a) (hab : a≤b)
    (thin : ∀ s, ThirdThinLeft109 a b s →
      GridSpan a b (a+b+1) (expected a b (a+b+1)))
    (neg : ∀ s, ThirdNegativeLeft109 a b s → ¬ WingAOPHit110 a b →
      GridSpan a b (a+b+1) (expected a b (a+b+1))) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  by_cases hp : WingAOPHit110 a b
  · exact wing_aop_grid110 hp
  exact third_gap_after_unified109 ha hab thin (fun s h => neg s h hp)

#print axioms wing_aop_grid110
#print axioms third_wing_unified_grid110
#print axioms third_gap_after_wing_aop110
end RectangularH3.EarlyTransport46

namespace RectangularH3.Backwards107
open EarlyTransport46

/-- The old first-band proof, when actually provided by the Archive,
already removes the entire Wing third gap from OpenCells. Never request
individual proofs in this region as well as the original field. -/
theorem no_wing_obligation_in_unified109 {P K : Scope} {a b : Nat}
    (h : Need (unifiedResidual109 P K) a b (a+b+1)) : ¬wing a b := by
  intro hw
  have he : a+b+1≤L a b+4 := by unfold L; omega
  exact h.active.2.2 (.inr (.inr (.inr ⟨hw,.inl he⟩)))

/-- Standalone 125-root reuse in the backward route; other Archive
components and remaining OpenCells retain their original types. -/
theorem all_after_wing_aop110 {P K : Scope} (m : Middle) (w : Archive K) :
    All P ↔ OpenCells (afterHit P (fun a b c =>
      thirdResolved ThirdWingUnifiedHit110 a b c ∨ historical K a b c)) :=
  all_after_third m w third_wing_unified_grid110

#print axioms no_wing_obligation_in_unified109
#print axioms all_after_wing_aop110
end RectangularH3.Backwards107
