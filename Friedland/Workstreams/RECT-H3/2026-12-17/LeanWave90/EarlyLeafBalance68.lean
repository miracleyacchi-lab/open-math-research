import EarlyResiduePath47
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Equiv.Set

namespace RectangularH3.EarlyTransport46
open scoped BigOperators
open EarlyResidue47

noncomputable def leafDebit {T I : Type*} [Fintype T] (who : T → I)
    (c : T → ℤ) (i : I) : ℤ := by
  classical
  exact ∑ t, if who t=i then c t else 0

theorem sum_leafDebit {T I : Type*} [Fintype T] [Fintype I] (who : T → I)
    (c : T → ℤ) : (∑ i, leafDebit who c i)=∑ t, c t := by
  classical
  unfold leafDebit
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  simp

theorem sum_paired_and_leaves {I J : Type*} [Fintype I] [Fintype J]
    (paired : I ↪ J) [DecidablePred (fun j : J => j∈Set.range paired)] (Q : J → ℤ) :
    (∑ i, Q (paired i)) + (∑ g : {j : J // j ∉ Set.range paired}, Q g.val) = ∑ j, Q j := by
  classical
  have hp : (∑ i, Q (paired i)) = ∑ g : Set.range paired, Q g.val := by
    exact (Equiv.ofInjective paired paired.injective).sum_comp (fun g => Q g.val)
  rw [hp]
  exact Fintype.sum_subtype_add_sum_subtype (fun j => j∈Set.range paired) Q

/-- Charge exactly the leaves assigned by the physical skeleton. The remaining
sender total is congruent to the sum at the paired physical receivers. -/
theorem leaf_paid_balance {I J : Type*} [Fintype I] [Fintype J]
    (paired : I ↪ J) [DecidablePred (fun j : J => j∈Set.range paired)] (who : {j : J // j∉Set.range paired} → I)
    (S : I → ℤ) (Q : J → ℤ) (P : ℤ)
    (h : (∑ i, S i) = ∑ j, Q j) :
    (∑ i : I, (S i - leafDebit who (fun g => charge P (Q g.val)) i)) ≡
      (∑ i, Q (paired i)) [ZMOD P] := by
  classical
  rw [Finset.sum_sub_distrib, sum_leafDebit, h, ←sum_paired_and_leaves paired Q]
  apply Int.modEq_iff_dvd.mpr
  have hd : P ∣ (∑ g : {j : J // j∉Set.range paired}, Q g.val) -
      ∑ g : {j : J // j∉Set.range paired}, charge P (Q g.val) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.dvd_sum (fun g _ => (Int.modEq_iff_dvd.mp (charge_congr P (Q g.val))))
  rw [show (∑ i, Q (paired i)) -
      ((∑ i, Q (paired i)) + (∑ g : {j : J // j∉Set.range paired}, Q g.val) -
        ∑ g : {j : J // j∉Set.range paired}, charge P (Q g.val)) =
      -((∑ g : {j : J // j∉Set.range paired}, Q g.val) -
        ∑ g : {j : J // j∉Set.range paired}, charge P (Q g.val)) by omega]
  exact dvd_neg.mpr hd

#print axioms leaf_paid_balance
end RectangularH3.EarlyTransport46
