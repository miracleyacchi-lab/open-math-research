import MultiEvery
import U2FABResult
namespace RectangularH3.HalfBox
open Backwards107 Backwards107.YearEnd Reduction980
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 50000
variable {a b r:ℕ}

theorem pair_cover (e:Pair a b r) : GridSpan a b (smallRankHigh0225 a b r) r := by
  rcases e with ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · rw [pair_ranks.1]
    exact MultiPlane.first
  · rw [pair_ranks.2.1]
    exact MultiPlane.second

theorem FAHalf : Box193 (fun a b r => A a b r ∧ Half a b r) := by
  intro a b r h w q d t u v
  cases hit:covered a b r with
  | true => exact grid w hit
  | false => exact pair_cover (last_pair h.1 w q h.2 hit)

theorem FA_after_multi (S:Scope) (sub:∀ {a b r}, S a b r → A a b r) :
    Box193 S ↔ Box193 (other S) := by
  refine ⟨fun g a b r h => g a b r h.1,?_⟩
  intro g a b r h w q d t u v
  by_cases z : Half a b r
  · exact FAHalf a b r ⟨sub h,z⟩ w q d t u v
  exact g a b r ⟨h,z⟩ w q d t u v

theorem half_complete : Box193 (fun a b r => (A a b r ∨ B a b r) ∧ Half a b r) := by
  intro a b r h
  rcases h with ⟨(h|h),e⟩
  · exact FAHalf a b r ⟨h,e⟩
  · exact FBHalf a b r ⟨h,e⟩

theorem remaining : finite1275 ↔ Box193 (other A) ∧ Box193 (other B) :=
  and_congr (FA_after_multi A (fun h=>h)) (FB_residual B (fun h=>h))

/-- Applicable to any later verified two-scope presentation of finite1275. -/
theorem refine_boxes {S T:Scope} (root:finite1275 ↔ Box193 S ∧ Box193 T) :
    finite1275 ↔ Box193 (other S) ∧ Box193 (other T) :=
  root.trans (and_congr (remove_half S) (remove_half T))

#print axioms refine_boxes
#print axioms pair_cover
#print axioms FAHalf
#print axioms FBHalf
#print axioms half_complete
#print axioms remaining
end RectangularH3.HalfBox
