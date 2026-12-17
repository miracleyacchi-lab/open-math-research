import WingThirdRoots1081
import SplitGridBatch27

namespace RectangularH3.EarlyTransport46
open SplitBatch27

def WingJointKeys108 (a b : Nat) : Prop := (a=19∧b=22) ∨ (a=20∧b=20) ∨ (a=24∧b=24)

theorem wing_joint_grid108 {a b : Nat} (h : WingJointKeys108 a b) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals exact wingThirdArchive1081.key (by decide) (by decide) (by decide)

#print axioms wing_joint_grid108
end RectangularH3.EarlyTransport46
