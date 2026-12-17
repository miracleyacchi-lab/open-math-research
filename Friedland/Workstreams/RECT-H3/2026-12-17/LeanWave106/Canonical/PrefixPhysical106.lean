import ThirdPhysicalTable105
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace RectangularH3.EarlyTransport46
open scoped BigOperators
noncomputable section

/-- The start of each packet is determined by earlier packets in its own fibre. -/
def prefixStart106 {n : ℕ} {I : Type} [DecidableEq I]
    (sz : Fin n → ℕ) (f : Fin n → I) (p : Fin n) : ℕ :=
  ∑ q ∈ Finset.univ.filter (fun q : Fin n => q < p ∧ f q = f p), sz q

theorem prefix_start_disjoint106 {n : ℕ} {I : Type} [DecidableEq I]
    (sz : Fin n → ℕ) (f : Fin n → I) {p q : Fin n}
    (hp : p < q) (hf : f p = f q) :
    prefixStart106 sz f p + sz p ≤ prefixStart106 sz f q := by
  let B : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => x < p ∧ f x = f p)
  let C : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => x < q ∧ f x = f q)
  have hn : p ∉ B := by simp [B]
  have hsub : insert p B ⊆ C := by
    intro x hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact ⟨hp,hf⟩
    · have hx' := (Finset.mem_filter.mp hx).2
      exact ⟨hx'.1.trans hp,hx'.2.trans hf⟩
  change (∑ x ∈ B, sz x)+sz p≤∑ x ∈ C, sz x
  simpa only [Finset.sum_insert hn, Nat.add_comm] using
    (Finset.sum_le_sum_of_subset hsub : (∑ x ∈ insert p B, sz x)≤∑ x ∈ C, sz x)

theorem prefix_start_fit106 {n : ℕ} {I : Type} [DecidableEq I]
    (sz : Fin n → ℕ) (f : Fin n → I) (cap : I → ℕ)
    (bounds : ∀ i, (∑ x ∈ Finset.univ.filter (fun q : Fin n => f q=i), sz x) ≤ cap i)
    (p : Fin n) :
    prefixStart106 sz f p + sz p ≤ cap (f p) := by
  let B : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => x < p ∧ f x = f p)
  let C : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => f x = f p)
  have hn : p ∉ B := by simp [B]
  have hsub : insert p B ⊆ C := by
    intro x hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_insert.mp hx with rfl|hx
    · rfl
    · exact (Finset.mem_filter.mp hx).2.2
  have hle : (∑ x ∈ B, sz x)+sz p ≤ ∑ x ∈ C, sz x := by
    simpa only [Finset.sum_insert hn,Nat.add_comm] using
      (Finset.sum_le_sum_of_subset hsub : (∑ x ∈ insert p B, sz x) ≤ ∑ x ∈ C, sz x)
  exact hle.trans (bounds (f p))

/-- No pairwise numerical checks: the ordered addresses themselves prove
disjointness. Each input certificate counts labels by fibre only. -/
def physicalPlanOfPrefix106 {n : ℕ} {I G : Type} [Fintype I] [Fintype G]
    [DecidableEq I] [DecidableEq G]
    (S : I → ℕ) (Q : G → ℕ) (W : ℕ) (ok : I → G → Prop)
    (sz : Fin n → ℕ) (s : Fin n → I) (t : Fin n → G)
    (sfit : ∀ i, (∑ x ∈ Finset.univ.filter (fun p : Fin n => s p=i), sz x) ≤ S i)
    (tfit : ∀ g, (∑ x ∈ Finset.univ.filter (fun p : Fin n => t p=g), sz x) ≤ Q g)
    (sc : (∑ p,sz p)=∑ i,S i) (tc : (∑ p,sz p)=∑ g,Q g)
    (hsize : ∀ p, sz p=0 ∨ W≤sz p ∧ sz p≤2*W-1)
    (hleg : ∀ p, ok (s p) (t p)) :
    PhysicalPacketPlan96 S Q W ok := by
  refine physicalPlanOfTable105 S Q W ok sz (prefixStart106 sz s) (prefixStart106 sz t) s t
    (prefix_start_fit106 sz s S sfit) (prefix_start_fit106 sz t Q tfit) ?_ ?_ sc tc hsize hleg
  · intro p q hne heq
    rcases lt_or_gt_of_ne hne with h|h
    · exact Or.inl (prefix_start_disjoint106 sz s h heq)
    · exact Or.inr (prefix_start_disjoint106 sz s h heq.symm)
  · intro p q hne heq
    rcases lt_or_gt_of_ne hne with h|h
    · exact Or.inl (prefix_start_disjoint106 sz t h heq)
    · exact Or.inr (prefix_start_disjoint106 sz t h heq.symm)

#print axioms physicalPlanOfPrefix106
end
end RectangularH3.EarlyTransport46
