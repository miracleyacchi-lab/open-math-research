import CenteredReverse108
import CenteredReceiving107
import Mathlib.LinearAlgebra.Matrix.Rank

/-! The CENTERED paired loads cannot leave any deficient slot: the paper's
lower bound on the total and the opposing-sort capacity test force equality
at every receiving third-axis coordinate. -/
namespace RectangularH3.Centered
open Matrix
open scoped BigOperators

theorem paired_exact_load108 {ι : Type*} [Fintype ι] (p q : ι → ℕ) (k : ℕ)
    (cap : ∀ h, p h+q h ≤ k)
    (total : Fintype.card ι*k ≤ ∑ h, (p h+q h)) :
    ∀ h, p h+q h = k := by
  classical
  intro h
  apply le_antisymm (cap h)
  by_contra! hlt
  have hs : (∑ j, (p j+q j)) < ∑ _j : ι, k := by
    exact Finset.sum_lt_sum (fun j _ => cap j) ⟨h,Finset.mem_univ _,hlt⟩
  have hc : (∑ _j : ι, k) = Fintype.card ι*k := by simp
  exact (not_lt_of_ge total) (hs.trans_eq hc)

theorem stacked_rows_span_of_tight108 {p q k : ℕ}
    (A : Matrix (Fin p) (Fin k) ℂ) (B : Matrix (Fin q) (Fin k) ℂ)
    (hcard : p+q = k) (h : Function.Surjective (Packet.stackRows A B).mulVec) :
    Function.Surjective (fun u => vecMul u (Packet.stackRows A B)) := by
  classical
  let C := Packet.stackRows A B
  have hr : C.rank = Fintype.card (Fin p ⊕ Fin q) := by
    change Module.finrank ℂ (LinearMap.range C.mulVecLin) = _
    rw [LinearMap.range_eq_top.mpr h,finrank_top,Module.finrank_fintype_fun_eq_card]
  have hs : Function.Surjective Cᵀ.mulVec := by
    change Function.Surjective Cᵀ.mulVecLin
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    change Cᵀ.rank = _
    rw [Matrix.rank_transpose,hr,Module.finrank_fintype_fun_eq_card,
      Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,hcard]
  intro v
  obtain ⟨u,hu⟩ := hs v
  exact ⟨u, by simpa only [Matrix.mulVec_transpose] using hu⟩

#print axioms paired_exact_load108
#print axioms stacked_rows_span_of_tight108
end RectangularH3.Centered
