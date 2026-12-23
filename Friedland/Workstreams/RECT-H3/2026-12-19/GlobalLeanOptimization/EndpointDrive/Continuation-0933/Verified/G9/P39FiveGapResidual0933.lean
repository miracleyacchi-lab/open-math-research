import P39FiveTrueRightGap0933
import FiveGapFiveResidual0933
namespace RectangularH3.Backwards107

/-- Exact remaining gap-five condition on the actual P39 scope at a
true right rank endpoint; no assumption that any listed candidate lives. -/
theorem five_p39_gap_five_residual0933 {b c : ℕ}
    (hs : Strict 5 b c)
    (ht : c=smallRankHigh0225 5 b (expected 5 b c))
    (hp : scopeAfterFive8120853 5 b c) :
    b+6≤c ∨ (b=5 ∧ c=10) ∨
      ∃ m,3≤m ∧ m≤25 ∧ m≠9 ∧ b=2*m ∧ c=2*m+5 ∧
      (m<14 ∨ 5*((m+1)/3+(m-1)/3)<3*(m+1)) := by
  have h36 : scopeAfterSeven77170711 5 b c := hp.1.1.1
  exact five_gap_five_residual0933 hs ht (five_p39_true_right_gap0933 hs ht hp)
    (p36_no_activeGroupedHit0411_0812 h36)
    (p36_scope_small_deficit_ancestor_facts0812 h36).2.1

/-- Reuse the existing unbounded first-axis Spare construction. For the
even middle-width gap 4t+3, this is the exact necessary width bound on
the actual P39 scope, not a search through finite widths. -/
theorem five_p39_even_parabolic_gap0933 {m t : ℕ}
    (hs : Strict 5 (2*m) (2*m+4*t+3))
    (hp : scopeAfterFive8120853 5 (2*m) (2*m+4*t+3)) :
    4*m+4*t+6≤5*(t*(4*t+6)) := by
  have h36 : scopeAfterSeven77170711 5 (2*m) (2*m+4*t+3) := hp.1.1.1
  apply le_of_not_gt
  intro h
  exact (p36_scope_small_deficit_ancestor_facts0812 h36).2.1
    (owner_divisor_even_spare0812 (d:=3) hs h)

/-- The corresponding odd width gap 4k+5, for every gap and width. -/
theorem five_p39_odd_parabolic_gap0933 {m k : ℕ}
    (hs : Strict 5 (2*m+1) (2*m+4*k+6))
    (hp : scopeAfterFive8120853 5 (2*m+1) (2*m+4*k+6)) :
    4*m+4*k+10≤5*(4*k*k+10*k+4) := by
  have h36 : scopeAfterSeven77170711 5 (2*m+1) (2*m+4*k+6) := hp.1.1.1
  apply le_of_not_gt
  intro h
  apply (p36_scope_small_deficit_ancestor_facts0812 h36).2.1
  have hc : 2*m+4*k+2+4=2*m+4*k+6 := by omega
  have hs' : Strict (2+3) (2*m+1) (2*m+4*k+2+4) := by rw [hc]; exact hs
  have h' : (2+3)*(4*k*k+6*k+2+2*2*k+2)<4*m+4*k+2*2+6 := by omega
  have hh := owner_divisor_odd_spare0812 (d:=2) hs' h'
  rw [hc] at hh
  exact hh

#print axioms five_p39_gap_five_residual0933
#print axioms five_p39_even_parabolic_gap0933
#print axioms five_p39_odd_parabolic_gap0933
end RectangularH3.Backwards107
