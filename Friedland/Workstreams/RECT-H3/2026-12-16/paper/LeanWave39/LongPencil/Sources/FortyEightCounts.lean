import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Union

/-!
Ordered low-weight products in FORTYEIGHT §3. All cardinality arguments
work for arbitrary slot-dependent, correlated deletions. No randomness.
-/
namespace RectangularH3.FortyEight

open Finset
variable {n q a : ℕ}

/-- The ordered tuples of exponent sum strictly less than the axis cutoff. -/
def words (n q a : ℕ) : Finset (Fin n → Fin q) :=
  univ.filter fun s => ∑ i, (s i).val < a

@[simp] theorem mem_words {s : Fin n → Fin q} :
    s ∈ words n q a ↔ ∑ i, (s i).val < a := by
  simp [words]

/-- B_n of the manuscript, not an unbounded stars-and-bars count. -/
def B (n q a : ℕ) := (words n q a).card

def survivors (a : ℕ) (lost : Fin n → Finset (Fin q)) : Finset (Fin n → Fin q) :=
  (words n q a).filter fun s => ∀ i, s i ∉ lost i

@[simp] theorem mem_survivors {s : Fin n → Fin q} {lost : Fin n → Finset (Fin q)} :
    s ∈ survivors a lost ↔ (∑ i, (s i).val < a) ∧ ∀ i, s i ∉ lost i := by
  simp [survivors]

/-- A fixed missing letter loses at most B_{n-1} products by puncturing
the corresponding position. The same proof works with any weight cutoff. -/
theorem puncture_le (i : Fin (n+1)) (j : Fin q) :
    ((words (n+1) q a).filter fun s => s i = j).card ≤ B n q a := by
  apply card_le_card_of_injOn (fun s => s ∘ i.succAbove)
  · intro s hs
    have h := mem_words.mp (mem_filter.mp hs).1
    rw [Fin.sum_univ_succAbove _ i] at h
    exact mem_words.mpr ((Nat.le_add_left _ _).trans_lt h)
  · intro s hs t ht he
    funext k
    by_cases hk : k = i
    · subst k
      exact (mem_filter.mp hs).2.trans (mem_filter.mp ht).2.symm
    obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hk
    exact congrFun he m

theorem survivors_bound (lost : Fin (n+1) → Finset (Fin q)) (a : ℕ) :
    B (n+1) q a ≤ (survivors a lost).card + (∑ i, (lost i).card) * B n q a := by
  classical
  let bad : Fin (n+1) → Fin q → Finset (Fin (n+1) → Fin q) :=
    fun i j => (words (n+1) q a).filter fun s => s i = j
  have cover : words (n+1) q a ⊆ survivors a lost ∪
      univ.biUnion (fun i => (lost i).biUnion (bad i)) := by
    intro s hs
    rw [mem_union,mem_survivors]
    by_cases h : ∀ i, s i ∉ lost i
    · exact .inl ⟨mem_words.mp hs,h⟩
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact .inr (mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr
      ⟨s i,hi,mem_filter.mpr ⟨hs,rfl⟩⟩⟩)
  apply (card_le_card cover).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add_left
  rw [Finset.sum_mul]
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro i _
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _j ∈ lost i, B n q a := sum_le_sum fun j _ => puncture_le i j
    _ = _ := by simp

/-- Equal-or-lower weight at a different tuple forces at least one
strictly earlier letter. This is the triangular evaluation order. -/
theorem earlier {s t : Fin n → Fin q} (hne : t ≠ s)
    (hw : ∑ i, (t i).val ≤ ∑ i, (s i).val) : ∃ i, t i < s i := by
  by_contra! h
  apply Nat.not_lt_of_ge hw
  apply sum_lt_sum (fun i _ => Fin.val_le_of_le (h i))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  exact ⟨i,mem_univ _, (show s i < t i from lt_of_le_of_ne (h i) (Ne.symm hi))⟩

#print axioms survivors_bound
#print axioms earlier
end RectangularH3.FortyEight
