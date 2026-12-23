import OuterOddT4WideHit0812

namespace RectangularH3.Backwards107
open EarlyTransport46

/-- Exact original-axis restatement of the arbitrary-h odd fourth-diagonal
old Hit. No restriction on h other than the accepted h≥12 budget. -/
theorem odd_four_original_budget_hit0933 {a b c : ℕ}
    (ha : 25≤a) (hoa : a%2=1) (hob : b%2=1)
    (hc : c=L a b+4)
    (hm : 100*(a/2)≤b/2) (hw : 2*(a*a)≤b) :
    pureNumericRosterHit1858 a b c := by
  let h:=a/2
  let m:=b/2
  have hA : a=OuterOddT4.A h := by dsimp [h,OuterOddT4.A]; omega
  have hB : b=2*m+1 := by dsimp [m]; omega
  have hC : c=2*m+OuterOddT4.A h+3 := by unfold L at hc; omega
  have hh : 12≤h := by dsimp [h]; omega
  have hwide : 2*(OuterOddT4.A h*OuterOddT4.A h)≤2*m+1 := by
    rw [←hA,←hB]; exact hw
  have hhit := odd_four_wide_old_hit0711 hh hm hwide
  rw [←hC,←hA,←hB] at hhit
  exact hhit

theorem p3_odd_four_original_budget_remainder0933 {a b c : ℕ}
    (ha : 25≤a) (hoa : a%2=1) (hob : b%2=1) (hc : c=L a b+4)
    (hp : scopeAfterPureNumericRoster1858 a b c) :
    b/2<100*(a/2) ∨ b<2*(a*a) := by
  by_contra! hn
  exact hp.2.2 (odd_four_original_budget_hit0933 ha hoa hob hc hn.1 hn.2)

#print axioms odd_four_original_budget_hit0933
#print axioms p3_odd_four_original_budget_remainder0933
end RectangularH3.Backwards107
