import SmallWideCoreCotangent149

namespace RectangularH3.FortyEight.SmallWide
open scoped BigOperators
noncomputable section
variable {G : Type*} [Fintype G] [DecidableEq G]
variable {n q R : G → ℕ} {p k : ℕ}

/-- Testing genuine product variations before block restriction: both
velocities have every ambient axis at their disposal. -/
def LiteralVariations149 (D : Blocks149 n q R p) (β : Label149 R → Out149 q → ℂ)
    (u : Label149 R → Fin p → ℂ) (v : Label149 R → Col149 n → ℂ) : ℂ :=
  ∑ l, ∑ d, β l d *
     ((∑ i, u l i * (∑ j, D.globalY l j * D.globalF i j d)) +
      (∑ j, v l j * (∑ i, D.x l i * D.globalF i j d)))

theorem unrestricted_variations_give_ordered149 (D : Blocks149 n q R p)
    (β : Label149 R → Out149 q → ℂ)
    (hrow : ∀ i : Fin p, k ≤ i.val → ∀ u d, rowSum149 D β i u d = 0)
    (hsel : ∀ i : Fin p, i.val < k → ∀ u j, ∑ d, rowSum149 D β i u d * D.globalF i j d = 0)
    (hvar : ∀ u v, LiteralVariations149 D β u v = 0) (g h : G) :
    OrderedCotangent149 D k g h (fun l d => β ⟨g,l⟩ ⟨h,d⟩) := by
  classical
  refine literal_ordered149 D β ⟨hrow,hsel,?_,?_⟩ g h
  · intro l j
    let v (l' : Label149 R) (j' : Col149 n) : ℂ := if l'=l ∧ j'=j then 1 else 0
    have he := hvar 0 v
    rw [LiteralVariations149,Finset.sum_eq_single l] at he
    · have h1 (d : Out149 q) :
          (∑ j', v l j' * (∑ i, D.x l i * D.globalF i j' d)) =
            ∑ i, D.x l i * D.globalF i j d := by
        rw [Finset.sum_eq_single j]
        · simp [v]
        · intro j' _ hj'
          simp [v,hj']
        · simp
      simpa [h1] using he
    · intro l' _ hl'
      simp [v,hl']
    · simp
  · intro l i
    let u (l' : Label149 R) (i' : Fin p) : ℂ := if l'=l ∧ i'=i then 1 else 0
    have he := hvar u 0
    rw [LiteralVariations149,Finset.sum_eq_single l] at he
    · have h1 (d : Out149 q) :
          (∑ i', u l i' * (∑ j, D.globalY l j * D.globalF i' j d)) =
            ∑ j, D.globalY l j * D.globalF i j d := by
        rw [Finset.sum_eq_single i]
        · simp [u]
        · intro i' _ hi'
          simp [u,hi']
        · simp
      simpa [h1] using he
    · intro l' _ hl'
      simp [u,hl']
    · simp

#print axioms unrestricted_variations_give_ordered149
end
end RectangularH3.FortyEight.SmallWide
