import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace RectangularH3.FortyEight
open Matrix
open scoped Matrix
noncomputable section
variable {K F P Q : Type*} [CommRing K] [CommRing F]
  [Fintype P] [DecidableEq P] [DecidableEq Q]

def pivotColumn136 (A : Matrix P P K) (B : Matrix P Q K) (j : Q) : P ⊕ Q → K :=
  Sum.elim (fun i => -(A.adjugate * B) i j) (fun i => if i = j then A.det else 0)

theorem map_pivotColumn136 (f : K →+* F) (A : Matrix P P K) (B : Matrix P Q K) (j : Q) :
    f ∘ pivotColumn136 A B j = pivotColumn136 (A.map f) (B.map f) j := by
  funext k
  cases k with
  | inl i =>
    change f (-(A.adjugate * B) i j) = -(((A.map f).adjugate * B.map f) i j)
    have ha : A.adjugate.map f = (A.map f).adjugate := f.map_adjugate A
    have hm : (A.adjugate * B).map f = (A.map f).adjugate * B.map f := by
      rw [Matrix.map_mul, ha]
    exact (map_neg f _).trans (congrArg (fun M : Matrix P Q F => -(M i j)) hm)
  | inr i =>
    by_cases h : i = j
    · simp only [Function.comp_apply, pivotColumn136, Sum.elim_inr, if_pos h]
      exact f.map_det A
    · simp only [Function.comp_apply, pivotColumn136, Sum.elim_inr, if_neg h, map_zero]

#print axioms map_pivotColumn136
end
end RectangularH3.FortyEight
