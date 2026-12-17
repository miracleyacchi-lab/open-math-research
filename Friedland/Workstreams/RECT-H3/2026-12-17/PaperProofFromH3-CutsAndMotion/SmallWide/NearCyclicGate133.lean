import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The actual NEAR12 §1 cyclic prefix test, with signed increments.
A single common integer shift realizes all donors simultaneously. -/
namespace RectangularH3.SmallWide.Near133
open Finset
open scoped BigOperators

def inclusivePrefix {a : ℕ} (δ : Fin a → ℤ) (i : Fin a) : ℤ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin a => j.val ≤ i.val), δ j

theorem cyclic_prefix_delta {n : ℕ} (δ : Fin (n+1) → ℤ)
    (hδ : ∑ i, δ i = 0) (i : Fin (n+1)) :
    inclusivePrefix δ i - inclusivePrefix δ ((finRotate (n+1)).symm i) = δ i := by
  classical
  by_cases hz : i=0
  · subst i
    have hf : (finRotate (n+1)).symm 0 = Fin.last n :=
      (finRotate _).symm_apply_eq.mpr (finRotate_last (n:=n)).symm
    have hlast : inclusivePrefix δ ((finRotate (n+1)).symm 0) = 0 := by
      rw [hf,inclusivePrefix]
      have hfull : Finset.univ.filter (fun j : Fin (n+1) => j.val ≤ (Fin.last n).val) =
          Finset.univ := by
        ext j
        have hj := j.isLt
        simp
        omega
      rw [hfull,hδ]
    have hone : Finset.univ.filter (fun j : Fin (n+1) => j.val ≤ (0 : Fin (n+1)).val) =
        {0} := by
      apply Finset.ext
      intro j
      rw [Finset.mem_filter,Finset.mem_singleton]
      change j ∈ Finset.univ ∧ j.val ≤ 0 ↔ j = 0
      simp only [Finset.mem_univ,true_and]
      exact ⟨fun h => Fin.ext (by change j.val=0; omega),fun h => by rw [h,Fin.val_zero]⟩
    rw [hlast,sub_zero,inclusivePrefix,hone,Finset.sum_singleton]
  · have hval : ((finRotate (n+1)).symm i).val = i.val-1 := coe_finRotate_symm_of_ne_zero hz
    have hp : 0 < i.val := by
      by_contra! h
      apply hz
      exact Fin.ext (by change i.val = 0; omega)
    let S : Finset (Fin (n+1)) := Finset.univ.filter (fun j =>
      j.val ≤ ((finRotate (n+1)).symm i).val)
    have hn : i ∉ S := by
      simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,hval]
      omega
    have hsplit : Finset.univ.filter (fun j : Fin (n+1) => j.val ≤ i.val) =
        insert i S := by
      ext j
      simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,hval,Fin.ext_iff]
      omega
    simp only [inclusivePrefix]
    rw [hsplit, Finset.sum_insert hn]
    change δ i + (∑ j ∈ S, δ j) - (∑ j ∈ S, δ j) = δ i
    omega

/-- The checked common-shift interval is sufficient for every donor's
cyclic target equation and both endpoint budgets. -/
theorem certified_shift {n : ℕ} (δ lo hi : Fin (n+1) → ℤ)
    (zeroSum : ∑ i, δ i = 0)
    (intersection : ∀ i j, lo i - inclusivePrefix δ i ≤ hi j-inclusivePrefix δ j) :
    ∃ y : Fin (n+1) → ℤ,
      (∀ i, lo i ≤ y i ∧ y i ≤ hi i) ∧
      (∀ i, y i-y ((finRotate (n+1)).symm i) = δ i) := by
  classical
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
    (fun i => lo i-inclusivePrefix δ i) (Finset.univ_nonempty : (Finset.univ : Finset (Fin (n+1))).Nonempty)
  let y (i : Fin (n+1)) := inclusivePrefix δ i + (lo j-inclusivePrefix δ j)
  refine ⟨y,?_,?_⟩
  · intro i
    have h₁ := hj i (Finset.mem_univ i)
    have h₂ := intersection j i
    dsimp only [y]
    omega
  · intro i
    have hh := cyclic_prefix_delta δ zeroSum i
    dsimp only [y]
    omega

/-- Signed deficit rearrangement avoids truncating eK-N on natural
numbers. The exact two delivered derivative counts imply both paper
receiving guards with the ordinary positions reserved. -/
theorem receiver_budget {M₁ M₂ d₁ y yprev N e K σ H : ℕ}
    (hY : y ≤ M₁*d₁)
    (cycle : (y : ℤ)-yprev = (M₁*d₁ : ℕ)-((e*K : ℕ)-(N : ℤ))-σ)
    (margin : M₁+M₂+σ+e*H ≤ N) :
    let D := M₁*d₁-y+yprev
    e*K ≤ N+D ∧ M₁+M₂+D+e*H ≤ e*K := by
  have hnat : M₁*d₁-y+yprev+N=e*K+σ := by omega
  omega

#print axioms cyclic_prefix_delta
#print axioms certified_shift
#print axioms receiver_budget
end RectangularH3.SmallWide.Near133
