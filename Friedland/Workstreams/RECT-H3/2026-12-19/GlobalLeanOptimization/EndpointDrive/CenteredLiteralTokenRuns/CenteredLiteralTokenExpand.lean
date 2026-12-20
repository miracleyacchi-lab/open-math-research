import CenteredLiteralTokenRuns
import CenteredTicketRunRead

namespace RectangularH3.Centered

def literalTokenBlocks (N f s m r : ℕ) (forcedBit : Bool) : List (Bool × ℕ) :=
  let gap := if 0 < r then 1 else 0
  [(forcedBit,f),(false,s),(true,m-r),(false,gap),(true,r),(false,N-(f+s+m+gap))]

private theorem token_true_append (xs ys : List Bool) (j : ℕ) :
    (xs ++ ys)[j]? = some true ↔
      xs[j]? = some true ∨ (xs.length ≤ j ∧ ys[j-xs.length]? = some true) := by
  by_cases h : j < xs.length
  · rw [List.getElem?_append_left h]
    simp [Nat.not_le.mpr h]
  · have hn : xs.length ≤ j := by omega
    have hz : xs[j]? = none := List.getElem?_eq_none hn
    rw [List.getElem?_append_right hn, hz]
    simp [hn]

theorem literalTokenBlocks_read {N f s m r j : ℕ} (hr : r ≤ m) (forcedBit : Bool) :
    (expandBits (literalTokenBlocks N f s m r forcedBit))[j]? = some true ↔
      (forcedBit = true ∧ j < f) ∨
      ∃ i : Fin m, j = f+i.val+s+(if m-r ≤ i.val then 1 else 0) := by
  rw [← literalTokenRuns_eq_pick hr forcedBit]
  simp only [literalTokenBlocks, expandBits, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, token_true_append, List.length_replicate, List.getElem?_replicate]
  unfold literalTokenRuns
  by_cases h : 0 < r <;> cases forcedBit <;> simp [h] <;> omega

#print axioms literalTokenBlocks_read
end RectangularH3.Centered
