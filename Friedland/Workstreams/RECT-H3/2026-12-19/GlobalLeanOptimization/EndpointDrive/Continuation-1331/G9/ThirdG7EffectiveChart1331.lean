import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace RectangularH3.ThirdG9
open scoped BigOperators

variable {K : Type*} [Field K] {I : Type*} [Fintype I] [DecidableEq I]

def g7Dot (x y : I → K) : K := ∑ j, x j * y j

/-- The coordinate-free part of the nonradical fibre is the punctured chart
parameter x, with pivot i, and all actual remaining coordinates of y. -/
def g7OnePivot (x : I → K) (i : I) (z : {j // j ≠ i} → K) : I → K :=
  fun j => if h : j = i then
      -(∑ a : {b // b ≠ i}, x a.val * z a) / x i
    else z ⟨j,h⟩

theorem g7_offPivot_sum (i : I) (f : I → K) :
    (∑ j : {j // j ≠ i}, f j.val) = ∑ j ∈ Finset.univ.erase i, f j := by
  exact (Finset.sum_subtype (Finset.univ.erase i) (by simp) f).symm

theorem g7_onePivot_dot_zero (x : I → K) (i : I) (h : x i ≠ 0)
    (z : {j // j ≠ i} → K) : g7Dot x (g7OnePivot x i z) = 0 := by
  have hp : (∑ j ∈ Finset.univ.erase i, x j * g7OnePivot x i z j) =
      ∑ j : {j // j ≠ i}, x j.val * z j := by
    rw [← g7_offPivot_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp [g7OnePivot, j.property]
  rw [g7Dot, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), hp]
  simp only [g7OnePivot, dite_true]
  field_simp; ring

/-- The selected pivot really identifies the entire incidence fibre,
not just a family contained in it. -/
theorem g7_onePivot_readback (x y : I → K) (i : I) (h : x i ≠ 0)
    (hy : g7Dot x y = 0) :
    g7OnePivot x i (fun j => y j.val) = y := by
  funext j
  by_cases hj : j = i
  · subst j
    have hh := Finset.sum_erase_add Finset.univ (fun j => x j * y j) (Finset.mem_univ i)
    rw [← g7_offPivot_sum] at hh
    unfold g7Dot at hy
    rw [hy] at hh
    simp only [g7OnePivot, dite_true]
    apply (div_eq_iff h).2
    rw [mul_comm]
    exact (neg_eq_iff_add_eq_zero).2 hh
  · simp [g7OnePivot,hj]

theorem g7_onePivot_nonzero_iff (x : I → K) (i : I)
    (z : {j // j ≠ i} → K) : g7OnePivot x i z ≠ 0 ↔ z ≠ 0 := by
  constructor
  · intro h hz
    subst z
    apply h
    funext j
    by_cases hj : j = i
    · subst j
      simp [g7OnePivot]
    · simp [g7OnePivot,hj]
  · intro h hz
    apply h
    funext j
    have he := congrFun hz j.val
    simpa [g7OnePivot,j.property] using he

omit [DecidableEq I] in
theorem g7_radical_fibre (y : I → K) : g7Dot (0 : I → K) y = 0 := by
  simp [g7Dot]

/-- Free coordinates away from a pivot, without a fabricated dummy slot. -/
theorem g7_offPivot_card (i : I) :
    Fintype.card {j // j ≠ i} = Fintype.card I - 1 := by
  rw [Fintype.card_subtype_compl]
  let _ : Unique {j // j = i} := ⟨⟨i,rfl⟩, fun j => Subtype.ext j.property⟩
  rw [show Fintype.card {j // j = i} = 1 from Fintype.card_unique]

#print axioms g7_onePivot_dot_zero
#print axioms g7_onePivot_readback
#print axioms g7_offPivot_card
#print axioms g7_onePivot_nonzero_iff
#print axioms g7_radical_fibre
end RectangularH3.ThirdG9
