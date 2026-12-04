import Std

namespace Erdos1052.ParityBridge

/-- Count occurrences, so duplicate signed values remain different terms. -/
def oddCount : List Int → Nat
  | [] => 0
  | x :: xs => (if x % 2 = 1 then 1 else 0) + oddCount xs

private theorem countAppend (a b : List Int) :
    oddCount (a ++ b) = oddCount a + oddCount b := by
  induction a with
  | nil => simp [oddCount]
  | cons x xs ih =>
    simp only [List.cons_append, oddCount, ih]
    omega

theorem parity (a : List Int) : a.sum % 2 = (oddCount a : Int) % 2 := by
  induction a with
  | nil => decide
  | cons x xs ih =>
    simp only [List.sum_cons, oddCount]
    by_cases hx : x % 2 = 1 <;> simp [hx] <;> omega

/-- With exactly two odd occurrences, every partition into signed zero sums has
one block containing both, and all preceding and following blocks contain none. -/
theorem twoOddSameBlock (blocks : List (List Int))
    (zero : ∀ b ∈ blocks, b.sum = 0)
    (two : oddCount blocks.flatten = 2) :
    ∃ pre b post, blocks = pre ++ b :: post ∧ oddCount b = 2 ∧
      oddCount pre.flatten = 0 ∧ oddCount post.flatten = 0 := by
  induction blocks with
  | nil => simp [oddCount] at two
  | cons b bs ih =>
    rw [List.flatten_cons, countAppend] at two
    have hb := parity b
    rw [zero b (.head _)] at hb
    by_cases empty : oddCount b = 0
    · obtain ⟨pre, w, post, eqn, hw, hp, ht⟩ :=
        ih (fun z hz => zero z (.tail _ hz)) (by omega)
      refine ⟨b :: pre, w, post, by simp [eqn], hw, ?_, ht⟩
      simp [List.flatten_cons, countAppend, empty, hp]
    · exact ⟨[], b, bs, rfl, by omega, rfl, by omega⟩

#print axioms parity
#print axioms twoOddSameBlock
end Erdos1052.ParityBridge
