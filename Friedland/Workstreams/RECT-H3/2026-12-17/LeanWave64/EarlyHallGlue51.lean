import EarlyTransportHall46
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The numerical last line of THIRD_GAP §2, applied *before*
dividing by the packet size. Nothing in this file claims a
divisibility or graph property for an unconstructed set of margins. -/
namespace RectangularH3.EarlyTransport46
open scoped BigOperators

variable {I J : Type*} [Fintype I] [Fintype J]

private theorem sum_le_card_mul {A : Type*} (Q : A → ℕ) (q : ℕ)
    (B : Finset A) (hQ : ∀ i, Q i ≤ q) (d : ℕ) (hd : B.card ≤ d) :
    (∑ i ∈ B, Q i) ≤ d*q := by
  calc
    (∑ i ∈ B, Q i) ≤ ∑ _i ∈ B, q := Finset.sum_le_sum (fun i _ => hQ i)
    _ = B.card*q := Finset.sum_const_nat (fun _ _ => rfl)
    _ ≤ d*q := Nat.mul_le_mul_right q hd

noncomputable def omitted {allowed : I → J → Prop} (A : Finset I) : Finset J := by
  classical
  exact Finset.univ \ neighbours allowed A

omit [Fintype I] in
theorem sum_neighbours_add_omitted {allowed : I → J → Prop} (Q : J → ℕ) (A : Finset I) :
    (∑ i ∈ omitted (allowed:=allowed) A, Q i) + (∑ i ∈ neighbours allowed A, Q i) =
      ∑ i, Q i := by
  classical
  exact Finset.sum_sdiff (f:=Q) (Finset.subset_univ (neighbours allowed A))

private theorem scale_div_sum {A : Type*} (P : ℕ) (Q : A → ℕ) (B : Finset A)
    (divides : ∀ i, P ∣ Q i) : P*(∑ i ∈ B, Q i/P) = ∑ i ∈ B, Q i := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Nat.mul_div_cancel' (divides i)

/-- Exact one-class Hall glue. The input margins are *after* legal residue
packet costs, still in units of original labels. The output is a bijection of indexed P-element packet seats. Their
physical labels are assigned by consecutive intervals afterward. -/
theorem match_divisible_residual {allowed : I → J → Prop}
    (P : ℕ) (hP : 0<P) (S : I → ℕ) (Q : J → ℕ) (s q : ℕ)
    (hBad : ∀ j, (forbidden allowed j).card ≤ 2)
    (hOne : ∀ i, (omitted (allowed:=allowed) {i}).card ≤ 2)
    (hTwo : ∀ i i', i≠i' → (omitted (allowed:=allowed) (pairSet i i')).card ≤ 1)
    (hSum : (∑ i, S i) = ∑ j, Q j)
    (hS : ∀ i, S i ≤ s) (hQ : ∀ j, Q j ≤ q)
    (hOneBudget : s+2*q ≤ ∑ j, Q j) (hTwoBudget : 2*s+q ≤ ∑ j, Q j)
    (hSDvd : ∀ i, P ∣ S i) (hQDvd : ∀ j, P ∣ Q j) :
    ∃ e : (Σ i, Fin (S i/P)) ≃ (Σ j, Fin (Q j/P)),
      ∀ u, allowed u.1 (e u).1 := by
  exact weighted_match (fun i => S i/P) (fun j => Q j/P) hBad (by
    apply Nat.eq_of_mul_eq_mul_left hP
    rw [scale_div_sum P S _ hSDvd,scale_div_sum P Q _ hQDvd,hSum]) (by
    intro i
    have loss := sum_le_card_mul Q q (omitted (allowed:=allowed) {i}) hQ 2 (hOne i)
    have split := sum_neighbours_add_omitted Q ({i} : Finset I) (allowed:=allowed)
    apply Nat.le_of_mul_le_mul_left _ hP
    rw [Nat.mul_div_cancel' (hSDvd i), scale_div_sum P Q _ hQDvd]
    have hi := hS i
    omega) (by
    intro i i' h
    have loss := sum_le_card_mul Q q (omitted (allowed:=allowed) (pairSet i i')) hQ 1 (hTwo i i' h)
    have split := sum_neighbours_add_omitted Q (pairSet i i') (allowed:=allowed)
    apply Nat.le_of_mul_le_mul_left _ hP
    rw [Nat.mul_add, Nat.mul_div_cancel' (hSDvd i), Nat.mul_div_cancel' (hSDvd i'),
      scale_div_sum P Q _ hQDvd]
    have hi := hS i
    have hi' := hS i'
    omega)

#print axioms match_divisible_residual
end RectangularH3.EarlyTransport46
