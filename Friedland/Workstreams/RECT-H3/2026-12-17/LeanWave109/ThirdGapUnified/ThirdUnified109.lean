import ThirdSupplementReuse108
import ThirdWingJoin108

namespace RectangularH3.EarlyTransport46
open ThirdSegment107 Backwards107

/-- No new witness is produced from interval membership alone.
Both input branches already conclude the exact GridSpan theorem. -/
def ThirdUnifiedHit109 (a b : Nat) : Prop :=
  CompactHit108 a b ∨ JointHit108 a b

theorem known_unified_grid109 {a b : Nat} (h : ThirdUnifiedHit109 a b) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  rcases h with h|⟨rfl,rfl⟩|h
  · exact grid_of_extendsCatalog h
  · exact Binary.grid_third_9_9_108
  · exact wing_joint_grid108 h

/-- The two remaining obligations at this gap. Existing analytic
coverage, interval membership and joint fixtures are removed first. -/
def ThirdThinLeft109 (a b s : Nat) : Prop :=
  ThirdThin107 a b s ∧ ¬ThirdUnifiedHit109 a b ∧
    ¬ (25 ≤ a ∧ 6*a ≤ b ∧ 696 ≤ b)

def ThirdNegativeLeft109 (a b s : Nat) : Prop :=
  ThirdNegative107 a b s ∧ ¬ThirdUnifiedHit109 a b ∧
    ¬ (25 ≤ a ∧ 6*a ≤ b ∧ 696 ≤ b)

theorem third_unified_left_iff109 {a b : Nat} :
    ThirdLeft107 ThirdUnifiedHit109 a b ↔
      (∃ s, ThirdThinLeft109 a b s) ∨ (∃ s, ThirdNegativeLeft109 a b s) := by
  constructor
  · rintro ⟨hw,hk,⟨s,hs⟩|⟨s,hs⟩⟩
    · exact .inl ⟨s,hs,hk,hw⟩
    · exact .inr ⟨s,hs,hk,hw⟩
  · rintro (⟨s,hs,hk,hw⟩|⟨s,hs,hk,hw⟩)
    · exact ⟨hw,hk,.inl ⟨s,hs⟩⟩
    · exact ⟨hw,hk,.inr ⟨s,hs⟩⟩

theorem third_unified_disjoint109 {a b s t : Nat}
    (thin : ThirdThinLeft109 a b s) (neg : ThirdNegativeLeft109 a b t) : False :=
  third_branches_disjoint107 thin.1 neg.1

/-- A signed third-gap route using the compact original 106 runs, 28
supplementary rows, four archival witnesses and the earlier analytic gate. -/
theorem third_gap_after_unified109 {a b : Nat} (ha : 4≤a) (hab : a≤b)
    (thin : ∀ s, ThirdThinLeft109 a b s →
      GridSpan a b (a+b+1) (expected a b (a+b+1)))
    (neg : ∀ s, ThirdNegativeLeft109 a b s →
      GridSpan a b (a+b+1) (expected a b (a+b+1))) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  apply third_grid_of_left107 ha hab known_unified_grid109
  intro h
  rcases third_unified_left_iff109.mp h with ⟨s,hs⟩|⟨s,hs⟩
  · exact thin s hs
  · exact neg s hs

#print axioms known_unified_grid109
#print axioms third_unified_left_iff109
#print axioms third_unified_disjoint109
#print axioms third_gap_after_unified109
end RectangularH3.EarlyTransport46

namespace RectangularH3.Backwards107
open EarlyTransport46

def unifiedResidual109 (P K : Scope) : Scope :=
  afterHit P (fun a b c =>
    thirdResolved ThirdUnifiedHit109 a b c ∨ historical K a b c)

theorem all_after_unified109 {P K : Scope} (m : Middle) (w : Archive K) :
    All P ↔ OpenCells (unifiedResidual109 P K) :=
  all_after_third m w known_unified_grid109

theorem strict_after_unified109 {K : Scope} (m : Middle) (w : Archive K) :
    Reference.H3 ↔ OpenCells (unifiedResidual109 full K) := by
  rw [Reference.strict_literal, official_iff_ends, ← all_iff_ends]
  exact all_after_unified109 m w

theorem literal_child_after_unified109 {K : Scope} (m : Middle) (w : Archive K) :
    Reference.H2 ↔ OpenCells (unifiedResidual109 child K) :=
  Reference.child_literal.trans (all_after_unified109 m w)

#print axioms all_after_unified109
#print axioms strict_after_unified109
#print axioms literal_child_after_unified109
end RectangularH3.Backwards107
