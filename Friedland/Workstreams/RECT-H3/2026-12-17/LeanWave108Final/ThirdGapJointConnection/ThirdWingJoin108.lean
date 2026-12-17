import ThirdNegativeReuse108
import WingThirdProof108

namespace RectangularH3.EarlyTransport46

/-- This branch is four exact historical witnesses plus the 106 checked
intervals. The three Wing points are not additional donor masks. -/
def KnownWithWingJoint108 (a b : Nat) : Prop :=
  NegativeKnown108 a b ∨ WingJointKeys108 a b

theorem known_with_wing_joint_grid108 {a b : Nat} (h : KnownWithWingJoint108 a b) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) :=
  h.elim negative_known_grid108 wing_joint_grid108

theorem third_gap_without_joint108 {a b : Nat} (ha : 4≤a) (hab : a≤b)
    (thin : ∀ s, ThirdThin107 a b s →
      GridSpan a b (a+b+1) (expected a b (a+b+1)))
    (neg : ∀ s, ThirdNegative107 a b s → ¬KnownWithWingJoint108 a b →
      GridSpan a b (a+b+1) (expected a b (a+b+1))) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) :=
  third_gap_filtered107 ha hab KnownWithWingJoint108 known_with_wing_joint_grid108 thin neg

theorem wing_joint_fresh19108 :
    ThirdNegative107 19 22 5 ∧ ThirdSegment107.covers 19 22 = false := by
  refine ⟨?_,by decide +kernel⟩
  unfold ThirdNegative107 ThirdBase107 ThirdFourFixture105
  decide

#print axioms wing_joint_fresh19108

theorem wing_joint_fresh20108 :
    ThirdNegative107 20 20 5 ∧ ThirdSegment107.covers 20 20 = false := by
  refine ⟨?_,by decide +kernel⟩
  unfold ThirdNegative107 ThirdBase107 ThirdFourFixture105
  decide

#print axioms wing_joint_fresh20108

theorem wing_joint_fresh24108 :
    ThirdNegative107 24 24 6 ∧ ThirdSegment107.covers 24 24 = false := by
  refine ⟨?_,by decide +kernel⟩
  unfold ThirdNegative107 ThirdBase107 ThirdFourFixture105
  decide

#print axioms wing_joint_fresh24108

#print axioms known_with_wing_joint_grid108
#print axioms third_gap_without_joint108
end RectangularH3.EarlyTransport46

namespace RectangularH3.Backwards107
open EarlyTransport46

def JointHit108 (a b : Nat) : Prop := (a=9 ∧ b=9) ∨ WingJointKeys108 a b

/-- All four selected widths are strict and true critical-rank endpoints.
This does not rely on the selected ambient scope. -/
theorem joint_hit_is_cap108 {a b : Nat} (h : JointHit108 a b) :
    Strict a b (a+b+1) ∧ (∀ P : Scope, Cap P a b (a+b+1)) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals
    exact ⟨⟨by decide,by decide,by decide,by decide⟩,fun _ _ _ => by decide⟩

/-- Exact final-route adapter for the regular catalogue and four
previously verified exception witnesses. -/
theorem all_after_joint108 {P K : Scope} (m : Middle) (w : Archive K) :
    All P ↔ OpenCells (afterHit P (fun a b c =>
      thirdResolved KnownWithWingJoint108 a b c ∨ historical K a b c)) :=
  all_after_third m w known_with_wing_joint_grid108

#print axioms joint_hit_is_cap108
#print axioms all_after_joint108
end RectangularH3.Backwards107
