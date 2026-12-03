import Std

namespace Erdos1052.GlobalBudget

/-- Finitely many initial fibers, each bounded among natural-number labels,
have a common bound. No explicit formula for a fiber bound is required. -/
theorem boundedInitialFibers (P : Nat → Prop) (rank : Nat → Nat)
    (fibers : ∀ k, ∃ B, ∀ n, P n → rank n = k → n ≤ B) (K : Nat) :
    ∃ B, ∀ n, P n → rank n ≤ K → n ≤ B := by
  induction K with
  | zero =>
    obtain ⟨B, hB⟩ := fibers 0
    exact ⟨B, fun n hn hk => hB n hn (by omega)⟩
  | succ k ih =>
    obtain ⟨A, hA⟩ := ih
    obtain ⟨B, hB⟩ := fibers (k + 1)
    refine ⟨max A B, ?_⟩
    intro n hn hk
    by_cases h : rank n ≤ k
    · exact Nat.le_trans (hA n hn h) (Nat.le_max_left A B)
    · exact Nat.le_trans (hB n hn (by omega)) (Nat.le_max_right A B)

/-- On natural-number labels, finiteness is equivalently boundedness. For the
application, P is unitary perfection, rank counts distinct odd prime divisors,
and exponent is the 2-adic valuation. The arithmetic valuation inequality and
the classical finite-fiber theorem are explicit inputs. -/
theorem globalExponentEquivalence (P : Nat → Prop) (rank exponent : Nat → Nat)
    (fibers : ∀ k, ∃ B, ∀ n, P n → rank n = k → n ≤ B)
    (dyadic : ∀ n, P n → rank n ≤ exponent n + 1)
    (size : ∀ n, P n → exponent n ≤ n) :
    (∃ B, ∀ n, P n → n ≤ B) ↔ (∃ A, ∀ n, P n → exponent n ≤ A) := by
  constructor
  · rintro ⟨B, hB⟩
    exact ⟨B, fun n hn => Nat.le_trans (size n hn) (hB n hn)⟩
  · rintro ⟨A, hA⟩
    obtain ⟨B, hB⟩ := boundedInitialFibers P rank fibers (A + 1)
    refine ⟨B, ?_⟩
    intro n hn
    exact hB n hn (Nat.le_trans (dyadic n hn) (Nat.succ_le_succ (hA n hn)))

#print axioms boundedInitialFibers
#print axioms globalExponentEquivalence
end Erdos1052.GlobalBudget
