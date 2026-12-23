import P43VariableZeroScope1015
import P42EarlyAncestors1015
import P44RankTopScope1015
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
] ["RectangularH3.Backwards107.spare_of_expected_owner_multiple2333"])

namespace RectangularH3.Backwards107
open scoped Nat

/-- The missing first-axis 7 case has the same quadratic bound as the
a≥8 argument. The true early ancestor P22 is used; no finite width list. -/
theorem p22_seven_positive_three_width1059 {b t : ℕ}
    (hs : Strict 7 b (7+b-2+t)) (ht : 1≤t) (ht' : t≤3)
    (h44 : scopeAfterGeneralFirstExcessShort1015 7 b (7+b-2+t)) : b≤147 := by
  have hp := (p42_early_ancestors1015 h44.1.1).2.2.2.1
  by_contra! hw
  let c:=7+b-2+t
  let r:=(7*(2*b+t)+3)/4
  let d:=4-(4*r-7*(2*b+t))
  let D:=7+b+c-2
  have hd : 1≤d := by dsimp [d,r]; omega
  have hD : 2*b≤D := by dsimp [D,c]; omega
  have hdD : D≤d*D := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right D hd
  have htB : 7*t*(2*7-4+t)≤273 := by
    rcases (show t=1 ∨ t=2 ∨ t=3 by omega) with h|h|h <;> rw [h] <;> decide
  have hin : 7*t*(2*7-4+t)<d*D := by omega
  have hr : expected 7 b c=r :=
    (early_rounding_exact0058 (by decide : 4≤7) hs.ordered₁ ht).mpr hin
  let m:=b/2
  have hm : 73≤m := by dsimp [m]; omega
  have hb : b=2*m+b%2 := by dsimp [m]; omega
  have hp10 : scopeAfterOdd7ShortShift2113 7 b c :=
    hp.1.1.1.1.1.1.1.1.1.1.1.1
  have hp8 : scopeAfterEvenT2Shift2113 7 b c := hp10.1.1
  have hp6 : scopeAfterFirstAxis7ShortShift2033 7 b c := hp8.1.1
  rcases (show t=1 ∨ t=2 ∨ t=3 by omega) with h1|h2|h3
  · by_cases he : b%2=0
    · apply hp6.2.2
      exact ⟨m,by omega,rfl,by omega,by dsimp [c]; omega⟩
    · apply hp10.2.2
      exact ⟨m,by omega,rfl,by omega,by dsimp [c]; omega⟩
  · by_cases he : b%2=0
    · apply hp8.2.2
      refine ⟨m,by decide,by omega,by omega,by dsimp [c]; omega,?_⟩
      rw [hr]
      dsimp [r]
      omega
    · have hr' : expected 7 b c=7*(m+1) := by
        rw [hr]
        dsimp [r]
        omega
      have hhit : allPencilSpareHit0243 7 b c :=
        Or.inr (Or.inl (spare_of_expected_owner_multiple2333 hs hr'))
      exact p44_scope_no_hit1015 h44 _ (by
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
        exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) hhit
  · have hhit : thirdAllFourHitNext 7 b c := ⟨by dsimp [c]; omega,Or.inr (by
        rw [hr,Nat.ceilDiv_eq_add_pred_div]; dsimp [r]; omega)⟩
    exact p44_scope_no_hit1015 h44 _ (by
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
        exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) hhit

/-- The a=7 fourth diagonal also has finite width. The odd half is the
old P22 Hit and the even half is an exact owner-multiple Spare fit. -/
theorem p22_seven_four_width1059 {b : ℕ}
    (hs : Strict 7 b (b+9)) (h44 : scopeAfterGeneralFirstExcessShort1015 7 b (b+9)) :
    b≤147 := by
  have hp := (p42_early_ancestors1015 h44.1.1).2.2.2.1
  by_contra! hw
  let m:=b/2
  by_cases he : b%2=0
  · have hb : b=2*m := by dsimp [m]; omega
    have hn : (7*(2*b+4)+3)/4=7*(m+1) := by omega
    have hdelta : 4-(4*((7*(2*b+4)+3)/4)-7*(2*b+4))=4 := by omega
    have hg : 7*4*(2*7-4+4) <
        (4-(4*((7*(2*b+4)+3)/4)-7*(2*b+4)))*(7+b+(7+b-2+4)-2) := by
      rw [hdelta]
      omega
    have hr := (early_rounding_exact0058 (a:=7) (b:=b) (t:=4)
      (by decide) hs.ordered₁ (by decide)).mpr hg
    rw [hn,show 7+b-2+4=b+9 by omega] at hr
    have hhit : allPencilSpareHit0243 7 b (b+9) :=
      Or.inr (Or.inl (spare_of_expected_owner_multiple2333 hs hr))
    exact p44_scope_no_hit1015 h44 _ (by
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
        exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) hhit
  · have hb : b=2*m+1 := by dsimp [m]; omega
    exact hp.2.2 ⟨m,by dsimp[m];omega,rfl,hb,by omega⟩

#print axioms p22_seven_positive_three_width1059
#print axioms p22_seven_four_width1059

theorem p44_seven_early_positive_width1059 {b c : ℕ}
    (hs : Strict 7 b c) (h1 : L 7 b<c) (h4 : c≤L 7 b+4)
    (hp : scopeAfterGeneralFirstExcessShort1015 7 b c) : b≤147 := by
  by_cases hfour : c=L 7 b+4
  · have hC : c=b+9 := by unfold L at hfour; omega
    rw [hC] at hs hp
    exact p22_seven_four_width1059 hs hp
  · let t:=c-L 7 b
    have ht : 1≤t := by dsimp[t];omega
    have ht' : t≤3 := by dsimp[t];omega
    have hC : c=7+b-2+t := by dsimp[t];unfold L at *;omega
    rw [hC] at hs hp
    exact p22_seven_positive_three_width1059 hs ht ht' hp

#print axioms p44_seven_early_positive_width1059
end RectangularH3.Backwards107
