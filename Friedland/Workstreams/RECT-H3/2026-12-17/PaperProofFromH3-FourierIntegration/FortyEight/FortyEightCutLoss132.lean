import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card

/-! The sharp loss of low-weight ordered products after arbitrary
correlated pivot erasures, FORTYEIGHT §3. No probabilistic independence
or assumption on which pivots were retained is used. -/
namespace RectangularH3.FortyEight
open scoped BigOperators

def lowChoices132 (n q A : ℕ) : Finset (Fin n → Fin q) :=
  Finset.univ.filter (fun j => (∑ i, (j i).val) < A)

def keptChoices132 {n q : ℕ} (A : ℕ) (missing : Fin n → Finset (Fin q)) :
    Finset (Fin n → Fin q) := by
  classical
  exact (lowChoices132 n q A).filter (fun j => ∀ i, j i ∉ missing i)

theorem low_fibre_card132 {n q A : ℕ} (i : Fin (n+1)) (j : Fin q) :
    ((lowChoices132 (n+1) q A).filter (fun v => v i=j)).card ≤
      (lowChoices132 n q A).card := by
  let C := (lowChoices132 (n+1) q A).filter (fun v => v i=j)
  apply Finset.card_le_card_of_injOn (fun (v : Fin (n+1) → Fin q) k => v (i.succAbove k))
  · intro v hv
    have hv' : (∑ k, (v k).val) < A := by
      simpa [C,lowChoices132] using (Finset.mem_filter.mp hv).1
    rw [Fin.sum_univ_succAbove (fun k => (v k).val) i] at hv'
    change (fun k => v (i.succAbove k)) ∈ lowChoices132 n q A
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    change (∑ k : Fin n, (v (i.succAbove k)).val) < A
    omega
  · intro u hu v hv h
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    funext k
    refine Fin.succAboveCases i ?_ (fun z => ?_) k
    · exact hu'.trans hv'.symm
    · exact congrFun h z

/-- For any prescribed joint pattern of removed pivots, at most
`B_n * sum_i |missing_i|` low tuples are lost from length `n+1`. -/
theorem arbitrary_cut_loss132 {n q A : ℕ} (missing : Fin (n+1) → Finset (Fin q)) :
    (lowChoices132 (n+1) q A).card ≤ (keptChoices132 A missing).card +
      (lowChoices132 n q A).card * ∑ i, (missing i).card := by
  classical
  let all := lowChoices132 (n+1) q A
  let kept := keptChoices132 A missing
  let F (i : Fin (n+1)) (j : Fin q) := all.filter (fun v => v i=j)
  let bad := Finset.univ.biUnion (fun i => (missing i).biUnion (F i))
  have hcover : all ⊆ kept ∪ bad := by
    intro v hv
    by_cases hmiss : ∀ i, v i ∉ missing i
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hmiss⟩)
    · push Not at hmiss
      obtain ⟨i,hi⟩ := hmiss
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨v i,hi,Finset.mem_filter.mpr ⟨hv,rfl⟩⟩⟩)
  have hbound : bad.card ≤ (lowChoices132 n q A).card * ∑ i, (missing i).card := by
    calc
      bad.card ≤ ∑ i : Fin (n+1), ((missing i).biUnion (F i)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ i : Fin (n+1), ∑ j ∈ missing i, (lowChoices132 n q A).card := by
        refine Finset.sum_le_sum (fun i _ => Finset.card_biUnion_le.trans ?_)
        exact Finset.sum_le_sum (fun j _ => low_fibre_card132 i j)
      _ = _ := by simp [Finset.sum_const,Finset.mul_sum,Nat.mul_comm]
  calc
    all.card ≤ (kept ∪ bad).card := Finset.card_le_card hcover
    _ ≤ kept.card + bad.card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_left hbound _

#print axioms low_fibre_card132
#print axioms arbitrary_cut_loss132
end RectangularH3.FortyEight
