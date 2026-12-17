import SixOneRootRadii134
import SixOneCycleNull134
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.EquivFin

namespace RectangularH3.FirstAxes.SixOne

open scoped BigOperators
open Polynomial
noncomputable section

/-- Every genuine simple root occurs once among the polynomial evaluation
knots, indexed by the actual determinant degree. -/
theorem complex_separable_roster (P : Polynomial ℂ) (hs : P.Separable) :
    ∃ t : Fin P.natDegree → ℂ, Function.Injective t ∧
      P = C P.leadingCoeff * ∏ i, (X-C (t i)) ∧ ∀ i, P.eval (t i)=0 := by
  classical
  have hsplit : P.Splits := IsAlgClosed.splits _
  let S := P.roots.toFinset
  have hcard : S.card=P.natDegree := by
    dsimp [S]
    rw [Multiset.card_toFinset, Multiset.dedup_eq_self.mpr (Polynomial.nodup_roots hs),
      hsplit.natDegree_eq_card_roots]
  let E : Fin P.natDegree ≃ S := (Finset.equivFinOfCardEq hcard).symm
  let t (i : Fin P.natDegree) : ℂ := (E i).val
  refine ⟨t,fun i j h => E.injective (Subtype.ext h), ?_, ?_⟩
  · have hprod : (∏ i, (X-C (t i))) = (P.roots.map (fun x => X-C x)).prod := by
      calc
        _ = (∏ i : ↥S, (X - C (i : ℂ))) := Equiv.prod_comp E (fun (i : ↥S) => X - C (i : ℂ))
        _ = _ := by
          rw [Finset.prod_coe_sort S (fun x : ℂ => X - C x)]
          change ((P.roots.dedup.map (fun x => X-C x)).prod) = _
          rw [Multiset.dedup_eq_self.mpr (Polynomial.nodup_roots hs)]
    rw [hprod]
    exact hsplit.eq_prod_roots
  · intro i
    exact Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp (E i).property)

theorem finRotate_orbitAll (n : ℕ) : OrbitAll (finRotate (n+1)) := by
  intro i j
  cases n with
  | zero =>
    refine ⟨0,?_⟩
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    simp only [pow_zero, Equiv.Perm.one_apply]
    omega
  | succ n =>
    exact Equiv.Perm.IsCycle.exists_pow_eq (isCycle_finRotate (n := n))
      (by simp) (by simp)

theorem finRotate_symm_cyclicPrev (n : ℕ) (i : Fin (n+1)) :
    (finRotate (n+1)).symm i=cyclicPrev i := by
  apply (finRotate (n+1)).injective
  rw [Equiv.apply_symm_apply]
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [cyclicPrev]
  · rw [cyclicPrev_succ]
    have h := finRotate_of_lt j.isLt
    exact h.symm

#print axioms complex_separable_roster
#print axioms finRotate_orbitAll
#print axioms finRotate_symm_cyclicPrev
end
end RectangularH3.FirstAxes.SixOne

