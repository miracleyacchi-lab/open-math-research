import WidthGroupedDegrees1338
namespace RectangularH3.WidthStep
open scoped BigOperators

/-- Retain the original reserved edge labels, distinct from the
grouped residual edges. No group-internal edge is created by the
joining operation. Counts are exact on the same vertex set. -/
theorem secure_join_edges1338 {A G R : Type*} [Fintype A] [Fintype G] [Fintype R]
    [DecidableEq A] [DecidableEq G] (grp : A→G)
    (d : A→ℕ) (s t : R→A) (hST : ∀ e,grp (s e)≠grp (t e))
    {m : ℕ} (rem : A→ℕ)
    (hSum : ∑ i,rem i=2*m)
    (hCap : ∀ j : G,(∑ i : {i // grp i=j},rem i.val)≤m)
    (hDegree : ∀ i, Fintype.card {e // i=s e∨i=t e}+rem i=d i) :
    ∃ f g : R⊕Fin m→A,
      (∀ e,f (.inl e)=s e ∧ g (.inl e)=t e) ∧
      (∀ e,grp (f e)≠grp (g e)) ∧
      (∀ i,Fintype.card {e // i=f e∨i=g e}=d i) := by
  classical
  obtain ⟨u,v,hG,hC⟩ := grouped_degree_edges1338 rem grp hSum hCap
  let f : R⊕Fin m→A := Sum.elim s u
  let g : R⊕Fin m→A := Sum.elim t v
  refine ⟨f,g,fun e=>⟨rfl,rfl⟩,?_,?_⟩
  · intro e
    cases e with
    | inl e=>exact hST e
    | inr e=>exact hG e
  · intro i
    let P : {e : R⊕Fin m // i=f e∨i=g e} ≃
        ({e : R // i=s e∨i=t e} ⊕ {e : Fin m // i=u e∨i=v e}) := {
      toFun x := match x with
        | ⟨.inl e,h⟩=>.inl ⟨e,h⟩
        | ⟨.inr e,h⟩=>.inr ⟨e,h⟩,
      invFun x := match x with
        | .inl ⟨e,h⟩=>⟨.inl e,h⟩
        | .inr ⟨e,h⟩=>⟨.inr e,h⟩,
      left_inv x := by rcases x with ⟨x,h⟩; cases x <;> rfl,
      right_inv x := by rcases x with ⟨x,h⟩|⟨x,h⟩ <;> rfl }
    rw [Fintype.card_congr P,Fintype.card_sum,hC i,hDegree i]

#print axioms secure_join_edges1338
end RectangularH3.WidthStep
