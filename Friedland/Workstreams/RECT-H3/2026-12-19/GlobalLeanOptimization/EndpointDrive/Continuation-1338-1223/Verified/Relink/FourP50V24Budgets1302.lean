import FourP50Long1225
import FourV24OddBudget1225
namespace RectangularH3.Backwards107
open RectangularH3.Four.V24

/-- The old short shift and Spare cuts give the precise long condition
used in the V24 odd branch. No new small-width witnesses. -/
theorem four_p50_wide_long1302 {b c : ℕ} (hs : Strict 4 b c)
    (hp : scopeAfterFiveM181140 4 b c) (hb : 10≤b) : b+4≤c := by
  have hlong := four_p50_long1225 hs hp
  by_contra! hn
  have he : c=b+3 := by omega
  have hh : fourShortShiftHit2253 4 b c := ⟨rfl,by omega,he⟩
  have hm : p50ActualCutList1140[79]'(by decide) ∈ p50ActualCutList1140 := List.getElem_mem _
  have hm' : fourShortShiftHit2253 ∈ p50ActualCutList1140 := hm
  have hn' := p50_scope_no_hit1140 hp fourShortShiftHit2253 hm'
  exact hn' hh

/-- Precisely the three paper branches (even, balanced odd, paired odd) on
the original P50 a=4 wide leaf; the geometry of §6.14/§6.24 is still needed. -/
theorem four_p50_v24_budgets1302 {b c : ℕ} (hs : Strict 4 b c)
    (hp : scopeAfterFiveM181140 4 b c) (hb : 10≤b) :
    (∃ m D k l : ℕ, expected 4 b c=2*m ∧ 0<l ∧ l≤m ∧ b=k+D ∧
      m=b+D ∧ 0<D ∧ D+2≤k ∧ c=m+l ∧ m<k*l ∧ k*l≤(D+2)*m) ∨
    (∃ m D k l : ℕ, expected 4 b c=2*m+1 ∧ b=k+D+1 ∧ m=b+D ∧
      c=m+1+l ∧ 0<D ∧ D+2≤k ∧ D+2≤l ∧ l≤m ∧
      k*l≤(D+2)*m ∧ (k+1)*(l+1)≤(D+3)*(m+1)) ∨
      Paired1225 b c := by
  have hlong := four_p50_wide_long1302 hs hp hb
  have hupper : c≤3*(b-1) := Nat.le_of_lt hs.upper
  let m := expected 4 b c/2
  have hm : expected 4 b c=2*m ∨ expected 4 b c=2*m+1 := by
    dsimp [m]; omega
  rcases hm with hm|hm
  · obtain ⟨D,k,l,hL,hLm,hB,hM,hD,hC,hLower,hBudget⟩ :=
      exact_budget1225 b c m (by omega) (by omega) hupper hm
    have hR := (rank_bounds1225 b c (by omega) (by omega) hupper).2.2.1
    exact .inl ⟨m,D,k,l,hm,hL,hLm,hB,hM,hD,by omega,hC,hLower,hBudget⟩
  · obtain ⟨D,k,l,hB,hM,hC,hD,hK,hL,hLm⟩ :=
      odd_parameters1225 hs hlong hm
    by_cases hO : k*l≤(D+2)*m
    · exact .inr (.inl ⟨m,D,k,l,hm,hB,hM,hC,hD,hK,hL,hLm,hO,second1225 hB hM hK hO⟩)
    · exact .inr (.inr (paired_of_gap1225 hB hM hC hm hK hLm (by omega)))

#print axioms four_p50_wide_long1302
#print axioms four_p50_v24_budgets1302
end RectangularH3.Backwards107
