import CenteredMaskChoice
import Mathlib.Algebra.BigOperators.Fin

/-! The exact bit witness is scattered onto original token labels,
without changing total weight or a forced secondary color. -/
namespace RectangularH3.Centered.MaskChoice
open scoped BigOperators

theorem encodes_sum140 {ws : List Nat} {bs : List Bool} {n : ℕ} (h : Encodes ws bs n) :
    (∑ j : Fin ws.length, if bs.getD j.val false then ws.getD j.val 0 else 0) = n := by
  induction h with
  | nil => simp
  | skip h ih =>
    simpa only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, List.getD_cons_zero,
      Bool.false_eq_true, if_false, Fin.val_succ, List.getD_cons_succ, zero_add] using
      (show _ = _ from rfl.trans ih)
  | take h ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, List.getD_cons_zero,
      eq_self, if_true, Fin.val_succ, List.getD_cons_succ]
    rw [ih]

theorem scatter_mask_of_bit140 {I : Type*} [Fintype I]
    (forced free : List Nat) (y : ℕ) (hy : forced.sum ≤ y)
    (e : Fin (forced ++ free).length ≃ I) (w : I → ℕ)
    (hw : ∀ j, w (e j) = (forced ++ free).getD j.val 0)
    (ok : (bits free).testBit (y - forced.sum) = true) :
    ∃ paint : I → Bool,
      (∀ j, j.val < forced.length → paint (e j) = true) ∧
      (∑ i, if paint i then w i else 0) = y := by
  obtain ⟨bs,henc⟩ := mask_of_bit forced free y hy ok
  let S := List.replicate forced.length true ++ bs
  let paint (i : I) := S.getD (e.symm i).val false
  refine ⟨paint,?_ ,?_⟩
  · intro j hj
    change S.getD (e.symm (e j)).val false = true
    rw [Equiv.symm_apply_apply]
    have hs : j.val < (List.replicate forced.length true).length := by simpa using hj
    unfold S
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hs, hj]
  · rw [← e.sum_comp]
    change (∑ j, if paint (e j) then w (e j) else 0) = y
    simp_rw [hw, paint, Equiv.symm_apply_apply]
    exact encodes_sum140 henc

#print axioms scatter_mask_of_bit140
end RectangularH3.Centered.MaskChoice
