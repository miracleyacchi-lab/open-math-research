import FourierShortConics129

/-! Actual ordinary columns at an ordinary-owner site. The sole missing
own column is displayed as a distinct virtual pivot, which may later be
deleted. Coefficient elimination acts on the real matrix given by ownQ. -/
namespace RectangularH3.FortyEight.FourierShort
noncomputable section
open scoped BigOperators

variable {K H I : Type*} [Field K] [Fintype H] [DecidableEq H]
  [Fintype I] [DecidableEq I]

def ownerDelta (alphas : H → I → K) (h₀ : H) (i₀ : I) (i : I) : K :=
  if i = i₀ then 1 else alphas h₀ i - alphas h₀ i₀

def ownerOrd (u lam : K) (alphas : H → I → K) (h₀ : H) (i₀ : I)
    (h : H) (i : I) : H → K :=
  if h = h₀ ∧ i = i₀ then Pi.single h₀ 1
  else (ownQ u lam (alphas h₀ i₀) h₀ (ordMark h (alphas h i) lam)).2

omit [Fintype H] [Fintype I] in
theorem ownerOrd_same (u lam : K) (alphas : H → I → K) (h₀ : H) (i₀ i : I) :
    ownerOrd u lam alphas h₀ i₀ h₀ i = Pi.single h₀ (ownerDelta alphas h₀ i₀ i) := by
  by_cases hi : i = i₀ <;> simp [ownerOrd, ownerDelta, hi, ownQ_ordinary_own]

omit [Fintype H] [Fintype I] in
theorem ownerOrd_other (u lam : K) (alphas : H → I → K)
    (h₀ h : H) (i₀ i : I) (hh : h ≠ h₀) :
    ownerOrd u lam alphas h₀ i₀ h i = Pi.single h 1 + Pi.single h₀ (alphas h i) := by
  simp [ownerOrd,hh,ownQ_ordinary_other _ _ _ _ _ _ hh]

def ownerSynthesis (u lam : K) (alphas : H → I → K) (h₀ : H) (i₀ : I)
    (x : H → I → K) (j : H) (k : I) : K :=
  ∑ h, ∑ i, x h i * (if k = i then ownerOrd u lam alphas h₀ i₀ h i j else 0)

/-- The two finite sums above are the actual chosen shared codes E_i;
only the term i=k contributes. -/
theorem ownerSynthesis_code (u lam : K) (alphas : H → I → K) (h₀ : H) (i₀ : I)
    (x : H → I → K) (j : H) (k : I) :
    ownerSynthesis u lam alphas h₀ i₀ x j k =
       ∑ h, x h k * ownerOrd u lam alphas h₀ i₀ h k j := by
  unfold ownerSynthesis
  apply Finset.sum_congr rfl
  intro h _
  rw [Fintype.sum_eq_single k]
  · simp
  · intro i hi
    simp [Ne.symm hi]

/-- Leaf rows are identities; only the actual owner row receives leakage.
No independence of the physical ordinary labels across h is assumed. -/
theorem ownerSynthesis_formula (u lam : K) (alphas : H → I → K) (h₀ : H) (i₀ : I)
    (x : H → I → K) (j : H) (k : I) :
    ownerSynthesis u lam alphas h₀ i₀ x j k =
      if j = h₀ then
        (∑ h ∈ Finset.univ.erase h₀, x h k * alphas h k) +
          x h₀ k * ownerDelta alphas h₀ i₀ k
      else x j k := by
  rw [ownerSynthesis_code]
  by_cases hj : j = h₀
  · subst j
    rw [if_pos rfl, ← Finset.sum_erase_add _ _ (Finset.mem_univ h₀)]
    rw [ownerOrd_same]
    simp only [Pi.single_eq_same, add_left_inj]
    apply Finset.sum_congr rfl
    intro h hh
    have hne := Finset.ne_of_mem_erase hh
    rw [ownerOrd_other _ _ _ _ _ _ _ hne]
    simp [Ne.symm hne]
  · rw [if_neg hj, Fintype.sum_eq_single j]
    · simp [ownerOrd_other u lam alphas h₀ j i₀ k hj, hj]
    · intro h hh
      by_cases h0 : h = h₀
      · subst h
        simp [ownerOrd_same u lam alphas h₀ i₀ k, hj]
      · simp [ownerOrd_other _ _ _ _ _ _ _ h0, hj, Ne.symm hh]

omit [Fintype H] [DecidableEq H] [Fintype I] in
private theorem delta_ne_zero (alphas : H → I → K) (h₀ : H) (i₀ : I)
    (hα : Function.Injective (alphas h₀)) (i : I) :
    ownerDelta alphas h₀ i₀ i ≠ 0 := by
  by_cases hi : i = i₀
  · simp [ownerDelta, hi]
  · simpa [ownerDelta, hi, sub_ne_zero] using (fun h => hi (hα h))

/-- The actual owner ordinary column system, with just the one explicitly
adjoined virtual pivot, is a basis in the ordinary quotient coordinates. -/
theorem ownerSynthesis_bijective (u lam : K) (alphas : H → I → K) (h₀ : H) (i₀ : I)
    (hα : Function.Injective (alphas h₀)) :
    Function.Bijective (ownerSynthesis u lam alphas h₀ i₀) := by
  constructor
  · intro x y h
    have eq (j) (k) := congrFun (congrFun h j) k
    simp only [ownerSynthesis_formula] at eq
    have hne (j : H) (hj : j ≠ h₀) (k : I) : x j k = y j k := by
      simpa [hj] using eq j k
    funext j k
    by_cases hj : j = h₀
    · subst j
      have hs : (∑ l ∈ Finset.univ.erase h₀, x l k * alphas l k) =
          ∑ l ∈ Finset.univ.erase h₀, y l k * alphas l k := by
        apply Finset.sum_congr rfl
        intro l hl
        rw [hne _ (Finset.ne_of_mem_erase hl)]
      have he := eq h₀ k
      simp only [if_true, hs, add_right_inj] at he
      exact mul_right_cancel₀ (delta_ne_zero _ _ _ hα _) he
    · exact hne j hj k
  · intro y
    let x : H → I → K := fun j k =>
      if j = h₀ then
        (y h₀ k - ∑ l ∈ Finset.univ.erase h₀, y l k * alphas l k) /
          ownerDelta alphas h₀ i₀ k
      else y j k
    refine ⟨x,?_⟩
    funext j k
    rw [ownerSynthesis_formula]
    by_cases hj : j = h₀
    · subst j
      rw [if_pos rfl]
      have hs : (∑ l ∈ Finset.univ.erase h₀, x l k * alphas l k) =
          ∑ l ∈ Finset.univ.erase h₀, y l k * alphas l k := by
        apply Finset.sum_congr rfl
        intro l hl
        simp [x,Finset.ne_of_mem_erase hl]
      rw [hs]
      simp only [x,if_pos rfl, div_mul_cancel₀ _ (delta_ne_zero _ _ _ hα _)]
      ring
    · simp [x,hj]

#print axioms ownerSynthesis_formula
#print axioms ownerSynthesis_bijective
end
end RectangularH3.FortyEight.FourierShort
