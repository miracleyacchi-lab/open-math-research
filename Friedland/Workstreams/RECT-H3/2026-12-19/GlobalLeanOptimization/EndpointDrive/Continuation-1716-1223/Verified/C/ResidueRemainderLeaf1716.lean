import ResidueRemainderGrid1716

namespace RectangularH3.Backwards107

/-- Concrete additional V24 q>1 balanced-colour periodic branch.
The explicit finite-remainder row condition is essential here. -/
def residueRemainderHit1716 : ℕ → ℕ → ℕ → Prop := fun a b c =>
  ∃ m s k p : ℕ, 3≤k ∧ 2≤s ∧ 2≤p ∧ p<k ∧ k+p+2≤m ∧ p*s≤m ∧
    k*m+p≤b ∧ deficit a b c=L a b+k*s ∧ s*(k*m+p)≤L a b+k*s ∧
    k*expected a b c≤(k*m+p)*(expected a b c-c) ∧
    p*((expected a b c-c)%k)<k

theorem valid_residue_remainder1716 :
    ∀ {a b c : ℕ}, Strict a b c → residueRemainderHit1716 a b c →
      GridSpan a b c (expected a b c) := by
  rintro a b c hs ⟨m,s,k,p,hk,hs3,hp2,hpk,hm,hsm,htb,hE,he,hbudget,hround⟩
  exact AxisGraph.strict_residue_remainder_slack_grid1716 hs hk hs3 hp2 hpk hm hsm htb hE he hbudget hround

/-- Exact second-leaf reduction preserving arbitrary remaining Q.
No previous exclusion is changed, and both physical witnesses are consumed. -/
theorem small_deficit_leaf_without_both_remainders_iff1716
    (Q : ℕ → ℕ → ℕ → Prop) :
    (∀ {a b c}, Strict a b c → Q a b c → deficit a b c≤3*b →
      GridSpan a b c (expected a b c)) ↔
    (∀ {a b c}, Strict a b c → Q a b c → deficit a b c≤3*b →
      ¬unitRemainderHit1550 a b c → ¬residueRemainderHit1716 a b c →
      GridSpan a b c (expected a b c)) := by
  rw [small_deficit_leaf_without_unit_remainder_iff1550 Q]
  constructor
  · intro h a b c hs hq hd hu _
    exact h hs hq hd hu
  · intro h a b c hs hq hd hu
    by_cases hr : residueRemainderHit1716 a b c
    · exact valid_residue_remainder1716 hs hr
    · exact h hs hq hd hu hr

#print axioms valid_residue_remainder1716
#print axioms small_deficit_leaf_without_both_remainders_iff1716
end RectangularH3.Backwards107
