import OddShared

namespace RectangularH3.ShortJoint
noncomputable section
open scoped BigOperators
variable {A B C P O N : Type*} [Fintype O] [Fintype N]
def LocalSpan (x : O → A → ℂ) (y : O ⊕ N → B → ℂ) (z : O ⊕ N → C → ℂ) : Prop :=
  ∀ T : A → B → C → ℂ, ∃ u : O ⊕ N → A → ℂ, ∃ v : O → B → ℂ,
    ∃ w : O → C → ℂ, ∀ i j l,
      T i j l = (∑ t, u t i * (y t j * z t l)) +
        (∑ t, (x t i * (v t j * z (.inl t) l) +
          x t i * (y (.inl t) j * w t l)))
def swapLabels (f : O ⊕ N → P) : N ⊕ O → P := fun t => f t.swap

def gluedX (x : O → A → ℂ) (p : N → P → ℂ) : O ⊕ N → A ⊕ P → ℂ
  | .inl o,.inl a => x o a
  | .inr n,.inr a => p n a
  | _,_ => 0

theorem glue_sum (x : O → A → ℂ) (p : N → P → ℂ)
    (y : O ⊕ N → B → ℂ) (z : O ⊕ N → C → ℂ)
    (ha : LocalSpan x y z) (hp : LocalSpan p (swapLabels y) (swapLabels z))
    (T : A ⊕ P → B → C → ℂ) :
    ∃ u : O ⊕ N → A ⊕ P → ℂ, ∃ v : O ⊕ N → B → ℂ,
      ∃ w : O ⊕ N → C → ℂ, ∀ i j l,
      T i j l = ∑ t, (u t i * (y t j * z t l) +
        gluedX x p t i *
        (v t j * z t l + y t j * w t l)) := by
  obtain ⟨u,v,w,h⟩ := ha (fun i => T (.inl i))
  obtain ⟨u',v',w',h'⟩ := hp (fun i => T (.inr i))
  refine ⟨fun t => Sum.elim (u t) (u' t.swap),Sum.elim v v',Sum.elim w w',?_⟩
  intro i j l
  cases i with
  | inl i =>
    rw [h i j l,Finset.sum_add_distrib,Fintype.sum_sum_type]
    simp [gluedX,mul_add,Finset.sum_add_distrib,add_comm]
  | inr i =>
    rw [h' i j l,Finset.sum_add_distrib,Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [gluedX,swapLabels,Sum.swap,mul_add,Finset.sum_add_distrib,add_comm,add_left_comm]

#print axioms glue_sum
end
end RectangularH3.ShortJoint
