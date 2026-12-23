import WidthShortTopBound1520
import WidthEarlyFirstAxesConsumer1442
import ScopeRankTopIncrement0711

namespace RectangularH3.Backwards107

/-- The exact remaining short-third-edge obligation of the actual
true-rank-top early leaf. Positive shifts keep their original inequality;
below the seam only genuine width-step bases remain. -/
def earlyRankJump1520 (a b c : ℕ) : Prop :=
  L a b<c ∨ b<a+2 ∨
    expected a b c≠expected a (b-2) (c-2)+a

/-- Use the *original* RankStepRecovery0225 P, not a new recovery
hypothesis on Q. Stable predecessors need not themselves be in P or
be rank-top; original recovery sends them to a true endpoint, and the
actual top bound keeps that endpoint in the same early width induction.
No extra Cap on Q, no new Scope. -/
theorem early_rank_jump_consume1520 (P : Scope) (hrec : RankStepRecovery0225 P) :
    (∀ {a b c},Strict a b c→ScopeRankTopGuard0711 P a b c→c≤L a b+4→
      GridSpan a b c (expected a b c)) ↔
    (∀ {a b c},Strict a b c→ScopeRankTopGuard0711 P a b c→c≤L a b+4→
      ¬shortEarlyClosedHit1442 a b c→earlyRankJump1520 a b c→
      GridSpan a b c (expected a b c)) := by
  constructor
  · intro h a b c hs hQ hc _ _
    exact h hs hQ hc
  · intro base a b c hs hQ hc
    revert a c
    induction b using Nat.strong_induction_on with
    | h b ih =>
      intro a c hs hQ hc
      by_cases hDone : shortEarlyClosedHit1442 a b c
      · exact valid_short_early_closed1442 hs hDone
      by_cases hJump : earlyRankJump1520 a b c
      · exact base hs hQ hc hDone hJump
      have hLne : c≠L a b := by
        intro he
        apply hDone
        exact Or.inl he
      have hcl : c<L a b := by
        by_contra! h
        exact hJump (Or.inl (by omega))
      have hb : a+2≤b := by
        by_contra! h
        exact hJump (Or.inr (Or.inl h))
      have hRank : expected a b c=expected a (b-2) (c-2)+a := by
        by_contra! h
        exact hJump (Or.inr (Or.inr h))
      have ha := hs.first
      have hbc := hs.ordered₂
      let B:=b-2
      let C:=c-2
      have hAB : a≤B := by dsimp[B];omega
      have hBC : B<C := by dsimp[B,C];omega
      have hCL : C<L a B := by unfold L at hcl ⊢;dsimp[B,C];omega
      have hUpper : L a B<Upper a B := by
        have hM : 9≤(a-1)*(B-1) :=
          Nat.mul_le_mul (by omega : 3≤a-1) (by omega : 3≤B-1)
        have hU : L a B+1≤Upper a B := by
          unfold L Upper
          have hBound := Nat.mul_le_mul_left (a-1) (show 3≤B-1 by omega)
          have hBound' := Nat.mul_le_mul_right (B-1) (show 3≤a-1 by omega)
          omega
        exact hU
      have hsOld : Strict a B C := ⟨ha,hAB,hBC,hCL.trans hUpper⟩
      obtain ⟨hr,hE⟩ := strict_rank_range0143 hsOld
      have oldGrid : GridSpan a B C (expected a B C) := by
        apply grid_from_rank_top_under_cuts0225 hrec hsOld hr hE rfl
        intro hp _
        obtain ⟨_,hsTop,hRankTop⟩ := small_deficit_rank_plateau_endpoint0143 hsOld hr hE rfl
        change Strict a B (smallRankHigh0225 a B (expected a B C)) at hsTop
        change expected a B (smallRankHigh0225 a B (expected a B C))=expected a B C at hRankTop
        have hTop : smallRankHigh0225 a B (expected a B C)=
            smallRankHigh0225 a B (expected a B (smallRankHigh0225 a B (expected a B C))) := by
          rw [hRankTop]
        have hBound := width_short_top_bound1520 hsOld hCL.le
        have h := ih B (by dsimp[B];omega) hsTop ⟨hp,hTop⟩ (by omega)
        rwa [hRankTop] at h
      have he := WidthStep.width_short_strict_step1405 ha hAB hBC.le
        (by unfold L at hCL;exact hCL) oldGrid
      change GridSpan a (B+2) (C+2) (expected a B C+a) at he
      dsimp[B,C] at he
      rwa [show b-2+2=b by omega,show c-2+2=c by omega,←hRank] at he

#print axioms early_rank_jump_consume1520
end RectangularH3.Backwards107
