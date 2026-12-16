import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic

namespace RectangularH3.ShortPencil.Steiner.Skolem

open Finset

/-- Count only usable three-point lines. This works with the actual Design
interface, which requires coverage and a global cardinality and does not
assume that every supplied line has three distinct points. -/
theorem head_odd {t m : ℕ} (ht : 0<t) (lines : Fin m → Finset (Fin t))
    (cover : ∀ i j : Fin t, i≠j → ∃ l k, lines l={i,j,k} ∧ i≠k ∧ j≠k)
    (budget : 3*(2*m)=t*(t-1)) : t%2=1 := by
  let U := univ.filter (fun l => (lines l).card=3)
  let A := fun i : Fin t => U.filter (fun l => i∈lines l)
  have cost (i : Fin t) : t-1≤(A i).card*2 := by
    have h : (univ.erase i) ⊆ (A i).biUnion (fun l => (lines l).erase i) := by
      intro j hj
      have ne := (mem_erase.mp hj).1.symm
      obtain ⟨l,k,hl,hik,hjk⟩ := cover i j ne
      refine mem_biUnion.mpr ⟨l,?_,?_⟩
      · simp only [A,U,mem_filter,mem_univ,true_and,hl]
        rw [card_insert_of_notMem (by simp [ne,hik]),card_insert_of_notMem (by simp [hjk]),card_singleton]
        exact ⟨rfl,by simp⟩
      · exact mem_erase.mpr ⟨Ne.symm ne,by simp [hl]⟩
    have h' := (card_le_card h).trans <|
      card_biUnion_le_card_mul (A i) (fun l => (lines l).erase i) 2 (by
        intro l hl
        have hi := (mem_filter.mp hl).2
        have hc := (mem_filter.mp ((mem_filter.mp hl).1)).2
        rw [card_erase_of_mem hi,hc])
    simpa only [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin] using h'
  have sumA : ∑ i, (A i).card=U.card*3 := by
    calc
      _ = ∑ i : Fin t, ∑ l ∈ U, if i∈lines l then 1 else 0 := by simp [A]
      _ = ∑ l ∈ U, ∑ i : Fin t, if i∈lines l then 1 else 0 := sum_comm
      _ = ∑ _l ∈ U, 3 := by
        refine sum_congr rfl fun l hl => ?_
        simpa using (show (lines l).card=3 from (mem_filter.mp hl).2)
      _ = U.card*3 := by simp
  by_contra h
  have hdeg (i : Fin t) : t≤(A i).card*2 := by have := cost i; omega
  have hs := sum_le_sum (s := (univ : Finset (Fin t))) (fun i _ => hdeg i)
  rw [← sum_mul,sumA,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have hs' : t*t≤U.card*3*2 := by simpa using hs
  have hU : U.card≤m := by simpa only [Fintype.card_fin] using card_le_univ U
  have hlt := Nat.mul_lt_mul_of_pos_left (show t-1<t by omega) ht
  omega

#print axioms head_odd
end RectangularH3.ShortPencil.Steiner.Skolem
