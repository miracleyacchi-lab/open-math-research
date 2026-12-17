import Mathlib.LinearAlgebra.StdBasis

/-! Coordinate witness for the MARKED local rank open. The pivot is an actual
radial, and every other radial comes from the opposite rectangle. -/
namespace RectangularH3.Paper
variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

def oppCells79 (i : I) (j : J) : Option {p : I × J // p.1 ≠ i ∧ p.2 ≠ j} ↪ I × J :=
  ⟨fun o => o.elim (i,j) Subtype.val, by
    intro u v h
    cases u with
    | none =>
      cases v with
      | none => rfl
      | some v =>
        exact False.elim (v.property.1 (congrArg Prod.fst h.symm))
    | some u =>
      cases v with
      | none =>
        exact False.elim (u.property.1 (congrArg Prod.fst h))
      | some v =>
        exact congrArg some (Subtype.ext h)⟩

def basisCell79 (p : I × J) : I × J → K := Pi.single p 1

omit [Fintype I] [Fintype J] in
theorem basisCell_product79 (p q : I × J) :
    basisCell79 (K:=K) p q =
      (Pi.single p.1 (1:K) : I → K) q.1 *
      (Pi.single p.2 (1:K) : J → K) q.2 := by
  by_cases h1 : q.1=p.1 <;> by_cases h2 : q.2=p.2 <;>
    simp [basisCell79,Pi.single_apply,Prod.ext_iff,h1,h2]

theorem opposite_independent79 (i : I) (j : J) :
    LinearIndependent K (basisCell79 (K:=K) ∘ oppCells79 i j) := by
  have he : (basisCell79 (K:=K) : I × J → _) = ⇑(Pi.basisFun K (I × J)) := by
    funext p
    exact (Pi.basisFun_apply K (I × J) p).symm
  rw [he]
  exact (Pi.basisFun K (I × J)).linearIndependent.comp _ (oppCells79 i j).injective

theorem cross_opposite_span79 (i : I) (j : J) :
    Submodule.span K
      ({v : I × J → K | ∃ p : I × J, (p.1=i ∨ p.2=j) ∧ v=basisCell79 p} ∪
        Set.range (basisCell79 ∘ oppCells79 i j)) = ⊤ := by
  have he : (basisCell79 (K:=K) : I × J → _) = ⇑(Pi.basisFun K (I × J)) := by
    funext p
    exact (Pi.basisFun_apply K (I × J) p).symm
  apply top_unique
  rw [← (Pi.basisFun K (I × J)).span_eq, ← he]
  apply Submodule.span_le.mpr
  rintro _ ⟨p,rfl⟩
  apply Submodule.subset_span
  by_cases hp : p.1=i ∨ p.2=j
  · exact Or.inl ⟨p,hp,rfl⟩
  · exact Or.inr ⟨some ⟨p, (not_or.mp hp)⟩, rfl⟩

#print axioms basisCell_product79
#print axioms opposite_independent79
#print axioms cross_opposite_span79
end RectangularH3.Paper
