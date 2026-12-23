import P40ExactCutList1015
open Lean Elab Command
set_option Elab.async false
run_cmd x2Replay1015 "/workspace/scratch/2ad3bf610b58/h3-small-1015/Stage/FiveS1Valid1015.olean" ["RectangularH3.Backwards107.fiveFirstExcessHit1015"]
run_cmd x2Replay1015 "/workspace/scratch/2ad3bf610b58/h3-root-1015/FiveS1Cut/FiveS1CutP401015.olean" ["RectangularH3.Backwards107.scopeAfterFiveFirstExcess1015"]
run_cmd x2Replay1015 "/workspace/scratch/2ad3bf610b58/h3-four-1015/FourS1ShortValid/FourS1ShortValid1015.olean" ["RectangularH3.Backwards107.fourFirstExcessShortHit1015"]
run_cmd x2Replay1015 "/workspace/scratch/2ad3bf610b58/h3-root-1015/FourS1ShortCut/FourS1ShortCutP411015.olean" ["RectangularH3.Backwards107.scopeAfterFourFirstExcessShort1015"]
namespace RectangularH3.Backwards107

def p42ActualCutList1015 : List Scope :=
  p40ActualCutList1015 ++ [fiveFirstExcessHit1015, fourFirstExcessShortHit1015]

theorem p42_scope_exact_fold1015 :
    scopeAfterFourFirstExcessShort1015 = p42ActualCutList1015.foldl afterHit full := by
  rfl

theorem p42_scope_no_hit1015 {a b c : Nat}
    (hp : scopeAfterFourFirstExcessShort1015 a b c) :
    ∀ H ∈ p42ActualCutList1015, ¬ H a b c := by
  rw [p42_scope_exact_fold1015] at hp
  exact (all_scope_fold_no_hit1015 p42ActualCutList1015 full hp).2

theorem p42_scope_iff_full_cap_no_hit1015 {a b c : Nat}
    (hc : Cap full a b c) :
    scopeAfterFourFirstExcessShort1015 a b c ↔
      ∀ H ∈ p42ActualCutList1015, ¬ H a b c := by
  rw [p42_scope_exact_fold1015, all_scope_fold_iff_full_cap1015 hc]
  exact ⟨And.right, fun h => ⟨trivial, h⟩⟩

#print axioms p42_scope_exact_fold1015
#print axioms p42_scope_no_hit1015
#print axioms p42_scope_iff_full_cap_no_hit1015
end RectangularH3.Backwards107
