import Mathlib

/-! Research candidates. Not compiled or kernel-audited in this environment.
The full forest and Matveev bridges are not claimed in this file. -/
namespace Erdos1052LeafPacking

/-- Arithmetic kernel: a separated numerator above one yields a positive surplus. -/
theorem surplus_of_gap {N R d : ℚ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hN : 1 + d ≤ N) (hR : 0 < R)
    (hInv : 1 - d/4 < 1/R) : 1+d/2 < N/R := by
  have hn : 0 < N := by linarith
  have hm := mul_lt_mul_of_pos_left hInv hn
  have hbase : 0 ≤ 1-d/4 := by linarith
  have hm2 := mul_le_mul_of_nonneg_right hN hbase
  have hsq : 0 ≤ d*(1-d) := mul_nonneg hd.le (by linarith)
  rw [div_eq_mul_inv]
  nlinarith

/-- If the normalized numerator were below one, it could not meet the source ratio. -/
theorem lower_side_impossible {N R d : ℚ} (hd : 0 < d)
    (hN : N ≤ 1-d) (hR : 1-d/4 < R) (hF : R ≤ N) : False := by
  linarith

/-- Abstract packing kernel for an injective assignment of distinct leaves. -/
theorem finite_packing {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (T : Finset β) (f : α → β)
    (hf : ∀ x ∈ S, f x ∈ T)
    (hi : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y) : S.card ≤ T.card := by
  classical
  have hsub : S.image f ⊆ T := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact hf y hy
  have hcard : (S.image f).card = S.card := by
    apply Finset.card_image_of_injOn
    exact hi
  rw [← hcard]
  exact Finset.card_le_card hsub

/-- Dyadic grid algebraic envelope, after the exact integer-pair count. -/
theorem grid_envelope (s : ℕ) : (2*s+17)^2 ≤ 4*(s+9)^2 := by
  nlinarith

#print axioms surplus_of_gap
#print axioms lower_side_impossible
#print axioms finite_packing
#print axioms grid_envelope
end Erdos1052LeafPacking
