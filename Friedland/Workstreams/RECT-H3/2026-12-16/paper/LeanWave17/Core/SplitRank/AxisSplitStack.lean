import AxisSplitPadding

/-! One incidence can be separated from a repeated label.
Diagonal success suffices; rank symmetry in families of Plücker
lines is neither asserted nor needed. -/
namespace RectangularH3.AxisGraph.Split
open Module Submodule
variable {I L V : Type} [Fintype I] [Fintype L] [AddCommGroup V] [Module ℂ V]
variable [Module.Finite ℂ V] {s : ℕ}

def cut (K : L → Submodule ℂ V) (T : Finset L) : Submodule ℂ V where
  carrier := {x | ∀ t ∈ T, x ∈ K t}
  zero_mem' := fun _ _ => Submodule.zero_mem _
  add_mem' hx hy t ht := (K t).add_mem (hx t ht) (hy t ht)
  smul_mem' a _ hx t ht := (K t).smul_mem a (hx t ht)

omit [Fintype L] in
theorem cut_rank (K : L → Submodule ℂ V)
    (h : ∀ t, finrank ℂ V ≤ finrank ℂ (K t)+s) (T : Finset L) :
    finrank ℂ V ≤ finrank ℂ (cut K T)+T.card*s := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have hh : cut K ∅ = ⊤ := top_unique (fun _ _ t ht => False.elim (Finset.notMem_empty t ht))
    rw [hh,finrank_top]
    omega
  | @insert i T hi ih =>
    have he : cut K (insert i T) = K i ⊓ cut K T := by
      ext x
      change (∀ t ∈ insert i T, x ∈ K t) ↔ x ∈ K i ∧ ∀ t ∈ T, x ∈ K t
      simp only [Finset.forall_mem_insert]
    have h1 := finrank_sup_add_finrank_inf_eq (K i) (cut K T)
    have h2 := (K i ⊔ cut K T).finrank_le
    have h3 := h i
    rw [he,Finset.card_insert_of_notMem hi,Nat.succ_mul]
    omega

theorem separate (K : I → L → Submodule ℂ V) (r : L)
    (hcod : ∀ i t, finrank ℂ V ≤ finrank ℂ (K i t)+s)
    (hok : ∀ i, ∀ x : V, (∀ t, x ∈ K i t) → x=0)
    (hsize : (Fintype.card L*s).choose s < Fintype.card I) :
    ∃ i j, i≠j ∧ ∀ x : V, (∀ t, t≠r → x ∈ K i t) → x ∈ K j r → x=0 := by
  classical
  by_contra h
  let T := Finset.univ.erase r
  let P := fun i => cut (K i) T
  let z := Fintype.card L*s-finrank ℂ V
  have ht : T.card*s+s = Fintype.card L*s := by
    rw [← Nat.succ_mul,show T.card.succ=Fintype.card L from
      (Finset.card_erase_add_one (Finset.mem_univ r)).trans Finset.card_univ]
  have hfr (i : I) : finrank ℂ V ≤ finrank ℂ (P i)+T.card*s := cut_rank _ (hcod i) T
  have hd (i : I) : Disjoint (P i) (K i r) := by
    apply Submodule.disjoint_def.mpr
    intro x hx hk
    apply hok i
    intro t
    by_cases he : t=r
    · rw [he]; exact hk
    · exact hx t (Finset.mem_erase.mpr ⟨he,Finset.mem_univ _⟩)
  have hp (i : I) : finrank ℂ (P i) ≤ s := by
    have he := finrank_sup_add_finrank_inf_eq (P i) (K i r)
    rw [(hd i).eq_bot,finrank_bot] at he
    have := (P i ⊔ K i r).finrank_le
    have := hcod i r
    omega
  have hz (i : I) : s ≤ finrank ℂ (P i)+z := by
    have := hfr i
    unfold z
    omega
  have hX (i j : I) (hij : i≠j) : ¬ Disjoint (P i) (K j r) := by
    intro hd'
    apply h
    refine ⟨i,j,hij,?_⟩
    intro x hx hk
    exact Submodule.disjoint_def.mp hd' x (fun t ht => hx t (Finset.mem_erase.mp ht).1) hk
  have hle := padded _ _ hp hz hd hX
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) hsize)
  have he : finrank ℂ V+z=Fintype.card L*s := by
    have := hfr i
    have := hp i
    unfold z
    omega
  rw [he] at hle
  exact (not_le_of_gt hsize) hle

#print axioms separate
end RectangularH3.AxisGraph.Split
