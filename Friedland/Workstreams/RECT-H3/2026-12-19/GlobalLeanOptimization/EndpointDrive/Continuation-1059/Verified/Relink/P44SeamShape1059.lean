import P43VariableZeroScope1015
import P42EarlyAncestors1015
import P44RankTopScope1015
import P44SevenEarlyWidth1059
open Lean Elab Command
set_option Elab.async false
run_cmd (replayEarlyProofTerms1015 [
  "/workspace/scratch/2ad3bf610b58/h3-root-0933/FourS1Fresh/FreshFinal/objects/PlateauEndpoint.olean",
  "/workspace/scratch/2ad3bf610b58/h3-root-0933/FourS1Fresh/FreshFinal/objects/UniformShape.olean",
  "/workspace/scratch/2ad3bf610b58/h3-root-0933/FourS1Fresh/FreshFinal/objects/MidSpareCritical.olean",
  "/workspace/scratch/2ad3bf610b58/h3-root-2333/OuterRank/OuterSpareArithmetic2333.olean",
  "/workspace/scratch/2ad3bf610b58/h3-g9-0225/BoundaryEvenR5/EarlyBoundaryEven0225.olean",
  "/workspace/scratch/2ad3bf610b58/h3-g9-0143/LowerOddR2/LowerOddRank0143.olean",
  "/workspace/scratch/2ad3bf610b58/h3-g9-0225/LowerOddR4/LowerOddOldGate0143.olean"
] ["RectangularH3.Backwards107.early_boundary_even_actual_hit0225",
  "RectangularH3.Backwards107.odd_lower_old_gate0143"])

namespace RectangularH3.Backwards107

theorem p44_seam_remaining1059 {a b c : ℕ}
    (hs : Strict a b c) (ha : 7≤a) (hc : c=L a b)
    (hp : scopeAfterGeneralFirstExcessShort1015 a b c) :
    ∃ h m, 3≤h ∧ a=2*h+1 ∧ b=2*m+1 ∧ c=2*m+2*h ∧ h≤m ∧
      m+1<h*(h-1) := by
  have hn := p44_scope_no_hit1015 hp
  have hnE : ¬allPencilSpareHit0243 a b c :=
    hn _ (by
        unfold p44ActualCutList1015
        apply List.mem_append.mpr
        left
        unfold p43ActualCutList1015
        apply List.mem_append.mpr
        left
        unfold p42ActualCutList1015
        apply List.mem_append.mpr
        left
        unfold p40ActualCutList1015
        exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))
  have heven : ¬(b%2=0 ∨ a%2=0) := fun h => hnE (early_boundary_even_actual_hit0225 hs hc h)
  let h := a/2
  let m := b/2
  have hh : 3≤h := by dsimp[h];omega
  have ha' : a=2*h+1 := by dsimp[h];omega
  have hb' : b=2*m+1 := by dsimp[m];omega
  have hc' : c=2*m+2*h := by unfold L at hc;omega
  have hm : h≤m := by have := hs.ordered₁;omega
  refine ⟨h,m,hh,ha',hb',hc',hm,?_⟩
  have hlt : m<h*(h-1) := by
    by_contra! hge
    have hab : 2*h+1≤2*m+1 := by omega
    have hhit : oddPencilActualHit2320 (2*h+1) (2*m+1) (2*m+2*h) :=
      Or.inr (Or.inl (odd_lower_old_gate0143 hh hge hab))
    rw [←ha',←hb',←hc'] at hhit
    exact hn _ (by
        unfold p44ActualCutList1015
        apply List.mem_append.mpr
        left
        unfold p43ActualCutList1015
        apply List.mem_append.mpr
        left
        unfold p42ActualCutList1015
        apply List.mem_append.mpr
        left
        unfold p40ActualCutList1015
        exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))) hhit
  by_contra! hge
  have hEq : m+1=h*(h-1) := by omega
  have hhit : lowerOddBoundaryHit0225 a b c := ⟨h,m,hh,hEq,ha',hb',hc'⟩
  exact hn _ (by
        unfold p44ActualCutList1015
        apply List.mem_append.mpr
        left
        unfold p43ActualCutList1015
        apply List.mem_append.mpr
        left
        unfold p42ActualCutList1015
        apply List.mem_append.mpr
        left
        unfold p40ActualCutList1015
        exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) hhit

#print axioms p44_seam_remaining1059
end RectangularH3.Backwards107
