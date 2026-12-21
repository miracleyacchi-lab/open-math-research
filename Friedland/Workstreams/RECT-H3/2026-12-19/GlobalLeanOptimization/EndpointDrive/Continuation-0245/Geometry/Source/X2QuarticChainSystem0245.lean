import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Logic.Function.Iterate

namespace RectangularH3.X2

variable {k V E : Type*} [Field k] [AddCommGroup V] [Module k V]
variable [AddCommGroup E] [Module k E]

/-- Variables actually present in (71): every numbered coefficient,
each intervening link and the coefficient of the terminal ordinary
column. Positive row steps are read after dividing out the polynomial
scale; a zero-length interval has no positive steps. -/
structure QuarticChainTrace0245 {q : ℕ} (len : Fin (q+1) → ℕ)
    (D T : V →ₗ[k] V) (N : V →ₗ[k] E) (Z : Fin (q+1) → V) where
  row : Fin (q+1) → ℕ → V
  link : Fin q → V
  terminal : V
  initial : ∀ j, row j 0 = Z j
  step : ∀ j i, i < len j → row j (i+1) = D (row j i)
  start_zero : N (Z 0) = 0
  stepped_zero : ∀ j i, 0 < i → i ≤ len j → N (row j i) = 0
  joined : ∀ j, Z j.succ = link j + T (row j.castSucc (len j.castSucc))
  link_zero : ∀ j, N (link j) = 0
  finish : terminal = -T (row (Fin.last q) (len (Fin.last q)))
  terminal_zero : N terminal = 0

theorem QuarticChainTrace0245.row_iterate {q : ℕ} {len : Fin (q+1) → ℕ}
    {D T : V →ₗ[k] V} {N : V →ₗ[k] E} {Z : Fin (q+1) → V}
    (A : QuarticChainTrace0245 len D T N Z) (j : Fin (q+1)) :
    ∀ i ≤ len j, A.row j i = (D : V → V)^[i] (Z j) := by
  intro i
  induction i with
  | zero => intro _; exact A.initial j
  | succ i IH =>
    intro hi
    rw [A.step j i (Nat.lt_of_succ_le hi), IH (Nat.le_of_succ_le hi),
      Function.iterate_succ_apply']

/-- Exact algebraic reduction to (72) on the original interval labels.
This leaves the spectral/explicit N,T rank calculation to the consumer;
no unknown is discarded in forming the link observation. -/
theorem quartic_chain_exact_system72_0245 {q : ℕ} (len : Fin (q+1) → ℕ)
    (D T : V →ₗ[k] V) (N : V →ₗ[k] E) (Z : Fin (q+1) → V) :
    Nonempty (QuarticChainTrace0245 len D T N Z) ↔
      N (Z 0) = 0 ∧
      (∀ j i, 0 < i → i ≤ len j → N ((D : V → V)^[i] (Z j)) = 0) ∧
      (∀ j : Fin q, N (Z j.succ) = N (T ((D : V → V)^[len j.castSucc] (Z j.castSucc)))) ∧
      N (T ((D : V → V)^[len (Fin.last q)] (Z (Fin.last q)))) = 0 := by
  constructor
  · rintro ⟨A⟩
    refine ⟨A.start_zero,?_,?_,?_⟩
    · intro j i hi hle
      rw [← A.row_iterate j i hle]
      exact A.stepped_zero j i hi hle
    · intro j
      rw [← A.row_iterate j.castSucc _ le_rfl, A.joined j, map_add, A.link_zero, zero_add]
    · have h := A.terminal_zero
      rw [A.finish, map_neg, A.row_iterate (Fin.last q) _ le_rfl, neg_eq_zero] at h
      exact h
  · rintro ⟨h0,hstep,hjoin,hend⟩
    let R (j : Fin (q+1)) (i : ℕ) := (D : V → V)^[i] (Z j)
    let L (j : Fin q) := Z j.succ - T (R j.castSucc (len j.castSucc))
    let F := -T (R (Fin.last q) (len (Fin.last q)))
    refine ⟨⟨R,L,F,?_,?_,h0,hstep,?_,?_,rfl,?_⟩⟩
    · intro _; rfl
    · intro j i _
      exact Function.iterate_succ_apply' (D : V → V) i (Z j)
    · intro j
      exact (sub_add_cancel _ _).symm
    · intro j
      change N (Z j.succ - T (R j.castSucc (len j.castSucc))) = 0
      rw [map_sub,hjoin,sub_self]
    · change N (-T (R (Fin.last q) (len (Fin.last q)))) = 0
      rw [map_neg,hend,neg_zero]

#print axioms quartic_chain_exact_system72_0245
end RectangularH3.X2
