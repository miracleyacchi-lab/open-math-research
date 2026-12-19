import CenteredOverlapAudit
namespace RectangularH3.Centered.Histogram

/-- A receiver can bypass its matching receipt if either the parts cannot
overlap, or their maximum possible loads fit even when they meet. No sorting
or permutation hypotheses are needed. -/
theorem paddedCount_of_uniformCap {m n e K W Z : Nat}
    (w : Fin m → Nat) (z : Fin n → Nat)
    (hm : m ≤ e) (hn : n ≤ e)
    (hw : ∀ i, w i ≤ W) (hz : ∀ i, z i ≤ Z)
    (hK : max W Z ≤ K) (hsep : m+n ≤ e ∨ W+Z ≤ K) :
    ∀ t ≤ K+1, paddedCount e w t + paddedCount e z (K+1-t) ≤ e := by
  apply paddedCount_of_pointwise (tailEmb hm) (Fin.castLEEmb hn)
  intro j
  have hW : W ≤ K := (le_max_left _ _).trans hK
  have hZ : Z ≤ K := (le_max_right _ _).trans hK
  have htail : (Equiv.refl (Fin m)).symm.toEmbedding.trans (tailEmb hm) = tailEmb hm := by
    ext i
    rfl
  have hhead : (Equiv.refl (Fin n)).symm.toEmbedding.trans (Fin.castLEEmb hn) = Fin.castLEEmb hn := by
    ext i
    rfl
  rw [← htail, ← hhead, padded_tail, padded_head]
  by_cases hi : e-m ≤ j.val <;> by_cases hj : j.val < n
  · simp only [if_pos hi, finGet, dif_pos hj]
    have hí : j.val-(e-m) < m := by have := j.isLt; omega
    rw [dif_pos hí]
    have hw' := hw ⟨j.val-(e-m),hí⟩
    have hz' := hz ⟨j.val,hj⟩
    simp only [Function.comp_apply, Equiv.refl_apply]
    omega
  · simp only [if_pos hi, finGet, dif_neg hj]
    have hí : j.val-(e-m) < m := by have := j.isLt; omega
    rw [dif_pos hí]
    simpa only [Function.comp_apply, Equiv.refl_apply,Nat.add_zero] using
      (hw ⟨j.val-(e-m),hí⟩).trans hW
  · rw [if_neg hi, finGet, dif_pos hj]
    simpa only [Function.comp_apply, Equiv.refl_apply,Nat.zero_add] using
      (hz ⟨j.val,hj⟩).trans hZ
  · simp [hi, finGet, hj]

#print axioms paddedCount_of_uniformCap


end RectangularH3.Centered.Histogram
