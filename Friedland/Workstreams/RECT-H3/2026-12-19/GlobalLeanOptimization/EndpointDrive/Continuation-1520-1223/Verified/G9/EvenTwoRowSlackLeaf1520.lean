import EvenTwoRowSlackGrid1520
import HalfRemainderLeaf1520

namespace RectangularH3.Backwards107

/-- Concrete integer sufficient family for the original small-deficit leaf.
This is an alternate two-row periodic construction, not the full §6.79
conditions (20), and is not an additional singleton cut. -/
def evenTwoRowSlackHit1520 : Scope := fun a b c =>
  ∃ m s : ℕ, s≤m ∧ 2≤s ∧ 5≤m ∧ 2*m+1≤b ∧
    deficit a b c=L a b+2*s ∧ s*(2*m+1)≤L a b+2*s ∧
    2*expected a b c≤(2*m+1)*(expected a b c-c)

theorem valid_even_two_row_slack1520 : Valid evenTwoRowSlackHit1520 := by
  rintro a b c hs ⟨m,s,hsm,hs2,hm,htb,hE,he,hbudget⟩
  exact AxisGraph.strict_even_two_row_slack_grid1520 hs hsm hs2 hm htb hE he hbudget

theorem small_deficit_leaf_without_even_two_row_slack_iff1520 (Q : Scope) :
    (∀ {a b c}, Strict a b c → Q a b c → deficit a b c≤3*b →
      GridSpan a b c (expected a b c)) ↔
    (∀ {a b c}, Strict a b c → Q a b c → deficit a b c≤3*b →
      ¬evenTwoRowSlackHit1520 a b c → GridSpan a b c (expected a b c)) := by
  constructor
  · intro h a b c hs hq hd _
    exact h hs hq hd
  · intro h a b c hs hq hd
    by_cases hr : evenTwoRowSlackHit1520 a b c
    · exact valid_even_two_row_slack1520 hs hr
    · exact h hs hq hd hr

#print axioms valid_even_two_row_slack1520
#print axioms small_deficit_leaf_without_even_two_row_slack_iff1520
end RectangularH3.Backwards107
