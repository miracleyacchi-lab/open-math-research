import UnitRemainderGrid1550

namespace RectangularH3.Backwards107

/-- Concrete arithmetic sufficient family, both exact q=1 period and
slack case satisfying the same integer row budget. -/
def unitRemainderHit1550 : ℕ → ℕ → ℕ → Prop := fun a b c =>
  ∃ m s k : ℕ, 3≤k ∧ 2≤s ∧ k+3≤m ∧ s≤m ∧ k*m+1≤b ∧
    deficit a b c=L a b+k*s ∧ s*(k*m+1)≤L a b+k*s ∧
    k*expected a b c≤(k*m+1)*(expected a b c-c)

-- Exact unfolding of ThirdOfficialAfterRestored387Ends.Scope/Goal/Valid.
-- Keep the physical leaf independent of that large completed-root import.
theorem valid_unit_remainder1550 :
    ∀ {a b c : ℕ}, Strict a b c → unitRemainderHit1550 a b c →
      GridSpan a b c (expected a b c) := by
  rintro a b c hs ⟨m,s,k,hk,hs3,hm,hsm,htb,hE,he,hbudget⟩
  exact AxisGraph.strict_unit_remainder_slack_grid1550 hs hk hs3 hm hsm htb hE he hbudget

theorem small_deficit_leaf_without_unit_remainder_iff1550 (Q : ℕ → ℕ → ℕ → Prop) :
    (∀ {a b c}, Strict a b c → Q a b c → deficit a b c≤3*b →
      GridSpan a b c (expected a b c)) ↔
    (∀ {a b c}, Strict a b c → Q a b c → deficit a b c≤3*b →
      ¬unitRemainderHit1550 a b c → GridSpan a b c (expected a b c)) := by
  constructor
  · intro h a b c hs hq hd _
    exact h hs hq hd
  · intro h a b c hs hq hd
    by_cases hr : unitRemainderHit1550 a b c
    · exact valid_unit_remainder1550 hs hr
    · exact h hs hq hd hr

#print axioms valid_unit_remainder1550
#print axioms small_deficit_leaf_without_unit_remainder_iff1550
end RectangularH3.Backwards107
