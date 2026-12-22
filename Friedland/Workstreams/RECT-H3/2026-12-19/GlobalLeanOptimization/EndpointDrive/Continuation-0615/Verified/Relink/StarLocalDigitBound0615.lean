import StarProjectedBound0615
namespace RectangularH3.StarBlocks0338
open Matrix Packed5 SparseTangentPacked2033
open scoped BigOperators

/-- On a new leaf row, every one of the 24 old marks kills at least one
of its two transverse factors. Thus each old arm contributes ≤112 to a
base-8192 digit; the five new marks contribute ≤336 each. No larger
radix, no repeated coefficients, and no unverified carry are used. -/
theorem local_digit_bound_twenty_nine0615 {a b c : ℕ} (X Y Z B : Tree)
    (i : Fin a) (j : Fin b) (k : Fin c) (l : ℕ)
    (hz : ∀ t : Fin 29, t.val<24 → fx Y t j=0 ∨ fx Z t k=0) :
    digit a b c 29 X Y Z B i j k l <8192 := by
  have hf (D : Tree) (t u : ℕ) : fx D t u≤4 := by unfold fx; omega
  have he (p : ℕ) : entry B p l≤7 := by unfold entry; omega
  have hsum : digit a b c 29 X Y Z B i j k l ≤
      ∑ t : Fin 29, if t.val<24 then (112 : ℕ) else 336 := by
    apply Finset.sum_le_sum
    intro t _
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul (hf Y t j) (hf Z t k)) (he (colId a b c 29 (t,.inl i)))
    have h2 := Nat.mul_le_mul (Nat.mul_le_mul (hf X t i) (hf Z t k)) (he (colId a b c 29 (t,.inr (.inl j))))
    have h3 := Nat.mul_le_mul (Nat.mul_le_mul (hf X t i) (hf Y t j)) (he (colId a b c 29 (t,.inr (.inr k))))
    dsimp only [arm]
    by_cases ht : t.val<24
    · rw [if_pos ht]
      rcases hz t ht with hzY|hzZ
      · simp only [hzY,zero_mul,mul_zero,zero_add,add_zero]
        exact h2
      · simp only [hzZ,zero_mul,mul_zero,zero_add,add_zero]
        exact h3
    · rw [if_neg ht]
      omega
  have htotal : (∑ t : Fin 29, if t.val<24 then (112 : ℕ) else 336)=4368 := by decide +kernel
  omega

#print axioms local_digit_bound_twenty_nine0615
end RectangularH3.StarBlocks0338
