import Mathlib

/-! Arithmetic and combinatorial bridges for the persistent divisor core argument.
Auxiliary candidates only; not the official H2 declaration. -/
namespace Erdos1052PersistentCore

/-- Exclude a normalized factor below 1 when its integer gap dominates the
source correction. The actual source identity supplies these hypotheses. -/
theorem exclude_below_one (r eps gap : ℚ) (heps : 0 < eps)
    (hg : eps ≤ gap) (hr : r ≤ 1 - gap) : r * (1 + eps) < 1 := by
  have hle : r ≤ 1 - eps := by linarith
  calc
    r * (1 + eps) ≤ (1 - eps) * (1 + eps) :=
      mul_le_mul_of_nonneg_right hle (by linarith)
    _ < 1 := by nlinarith [mul_pos heps heps]

/-- A positive charged edge exists unless the remaining exponent mass is at
most K. The paper proof constructs this edge using coprime quotient packets.
Induction on remaining budget then bounds the whole exponent mass. -/
theorem charged_descent_bound {α : Type*} (mass budget : α → ℕ) (K : ℕ)
    (hstep : ∀ s, K < mass s → ∃ t,
      mass t + 1 = mass s ∧ budget t < budget s) (s : α) :
    mass s ≤ K + budget s := by
  have aux : ∀ b : ℕ, ∀ u : α, budget u ≤ b → mass u ≤ K + b := by
    intro b
    induction b with
    | zero =>
      intro u hu
      by_contra h
      obtain ⟨v, _, hv⟩ := hstep u (by omega)
      omega
    | succ b ih =>
      intro u hu
      by_cases h : mass u ≤ K
      · omega
      · obtain ⟨v, hm, hv⟩ := hstep u (by omega)
        have hv' : budget v ≤ b := by omega
        have hmv := ih v hv'
        omega
  exact aux (budget s) s le_rfl

/-- Finite nonnegative charge along a monotone chain eventually stabilizes. -/
theorem monotone_bounded_stabilizes (f : ℕ → ℕ) (hf : Monotone f)
    (B : ℕ) (hb : ∀ n, f n ≤ B) :
    ∃ N : ℕ, ∀ n ≥ N, f n = f N := by
  revert hb
  induction B with
  | zero =>
    intro hb
    refine ⟨0, ?_⟩
    intro n hn
    have h1 := hb n
    have h0 := hb 0
    omega
  | succ B ih =>
    intro hb
    by_cases ht : ∃ N : ℕ, f N = B + 1
    · obtain ⟨N, hN⟩ := ht
      refine ⟨N, ?_⟩
      intro n hn
      have hl := hf hn
      have hu := hb n
      omega
    · apply ih
      intro n
      have hu := hb n
      have hne : f n ≠ B + 1 := fun he => ht ⟨n, he⟩
      omega

/-- Combine small- and large-charge step counts without division. -/
theorem charge_count_mul (n s l X W C : ℕ)
    (hn : n ≤ s + l) (hs : s ≤ C) (hl : (W+1)*l ≤ X) :
    (W+1)*n ≤ (W+1)*C + X := by
  have h := Nat.mul_le_mul_left (W+1) hn
  rw [Nat.mul_add] at h
  have hs' := Nat.mul_le_mul_left (W+1) hs
  omega

#print axioms exclude_below_one
#print axioms charged_descent_bound
#print axioms monotone_bounded_stabilizes
#print axioms charge_count_mul
end Erdos1052PersistentCore
