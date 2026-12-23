import HalfRemainderGrid1338
import ThirdOfficialAfterRestored387Ends

namespace RectangularH3.Backwards107

/-- Genuine arithmetic half-period region. This is not an official cut. -/
def halfRemainderHit1520 : Scope := fun a b c =>
  ∃ m s : ℕ, s≤m ∧ 2≤s ∧ 5≤m ∧ 2*m+1≤b ∧
    deficit a b c=L a b+2*s ∧ s*(2*m+1)=L a b+2*s

theorem valid_half_remainder1520 : Valid halfRemainderHit1520 := by
  rintro a b c hs ⟨m,s,hsm,hs2,hm,htb,hE,he⟩
  exact AxisGraph.strict_half_remainder_grid1338 hs hsm hs2 hm htb hE he

theorem small_deficit_leaf_without_half_remainder_iff1520 (Q : Scope) :
    (∀ {a b c}, Strict a b c → Q a b c → deficit a b c≤3*b →
      GridSpan a b c (expected a b c)) ↔
    (∀ {a b c}, Strict a b c → Q a b c → deficit a b c≤3*b →
      ¬halfRemainderHit1520 a b c → GridSpan a b c (expected a b c)) := by
  constructor
  · intro h a b c hs hq hd _
    exact h hs hq hd
  · intro h a b c hs hq hd
    by_cases hr : halfRemainderHit1520 a b c
    · exact valid_half_remainder1520 hs hr
    · exact h hs hq hd hr

#print axioms valid_half_remainder1520
#print axioms small_deficit_leaf_without_half_remainder_iff1520
end RectangularH3.Backwards107
