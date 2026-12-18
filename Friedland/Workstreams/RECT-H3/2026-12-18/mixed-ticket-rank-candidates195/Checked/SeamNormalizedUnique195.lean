import SeamIntegerPrimitive195

/-! The normalized nonnegative budgets are independent of the starting
representative and of which minimizer is used. A constructed cyclic
primitive can therefore substitute for the original balance array. -/
namespace RectangularH3.SmallWide

theorem cyclic_normalized_unique195 {a : ℕ} [NeZero a]
    (S T : ZMod a → ℤ) (s t : ZMod a)
    (hst : ∀ i, S i-S (i-1)=T i-T (i-1))
    (hs : ∀ i, S s≤S i) (ht : ∀ i, T t≤T i) :
    ∀ i, (S i-S s).toNat=(T i-T t).toNat := by
  let f (i : ZMod a) := ((S i:ℝ)-(T i:ℝ))
  have hf (i : ZMod a) : f i=f (i-1) := by
    have h : (S i:ℝ)-(S (i-1):ℝ)=(T i:ℝ)-(T (i-1):ℝ) := by
      exact_mod_cast hst i
    dsimp only [f]
    linarith only [h]
  have d (i j : ZMod a) : S i-S j=T i-T j := by
    have h := (seam_cyclic_constant193 f hf i).trans (seam_cyclic_constant193 f hf j).symm
    change (S i:ℝ)-(T i:ℝ)=(S j:ℝ)-(T j:ℝ) at h
    have he : (S i:ℝ)-(S j:ℝ)=(T i:ℝ)-(T j:ℝ) := by linarith only [h]
    exact_mod_cast he
  have he : T s=T t := by have h₁ := hs t; have h₂ := ht s; have h₃ := d t s; omega
  intro i
  exact congrArg Int.toNat (by rw [d,he])

#print axioms cyclic_normalized_unique195
end RectangularH3.SmallWide
