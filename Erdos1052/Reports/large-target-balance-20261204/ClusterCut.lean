import Std

namespace Erdos1052.ClusterCut

/-- Inputs for a single nonempty selected set of rows.  The common internal
factor can include transfers in both directions between any two members.
Let sources be their full shifted product, and targets their prime-power
product without the extra dyadic copy. -/
theorem cancel_internal (sources targets common incoming outgoing delta : Nat)
    (row_split : sources = common * outgoing)
    (col_split : 2^delta * targets = common * incoming) :
    sources * incoming = targets * (2^delta * outgoing) := by
  calc
    sources * incoming = (common * incoming) * outgoing := by rw [row_split]; ac_rfl
    _ = targets * (2^delta * outgoing) := by rw [← col_split]; ac_rfl

/-- After cancellation, strict abundance leaves an unreduced positive integer
numerator. The positive difference is at least one even if the cut quotient
has not been reduced to coprime numerator and denominator. -/
theorem denominator_gap (sources targets incoming outgoing delta : Nat)
    (input_pos : 0 < incoming)
    (abundant : targets < sources)
    (identity : sources * incoming = targets * (2^delta * outgoing)) :
    1 ≤ 2^delta * outgoing - incoming ∧
    targets ≤ (sources-targets) * incoming := by
  have hs := Nat.mul_lt_mul_of_pos_right abundant input_pos
  rw [identity] at hs
  have hb : incoming < 2^delta * outgoing := by
    by_cases h : incoming < 2^delta * outgoing
    · exact h
    have hn : 2^delta * outgoing ≤ incoming := by omega
    exact False.elim ((Nat.not_lt_of_ge (Nat.mul_le_mul_left targets hn)) hs)
  have he := Nat.mul_le_mul_left targets (show incoming+1 ≤ 2^delta * outgoing by omega)
  rw [Nat.mul_add, Nat.mul_one, ← identity] at he
  rw [Nat.sub_mul]
  omega

#print axioms cancel_internal
#print axioms denominator_gap
end Erdos1052.ClusterCut
