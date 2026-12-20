import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators Matrix
open Matrix

/-- Since every mark in group g is specialized to the same third basis
axis g, the literal products have disjoint third support across groups.
The middle coordinates chosen by different groups need not be disjoint. -/
def d1ThirdBlockRows {K G A : Type*} [Zero K] [DecidableEq G]
    {I : G → Type*} (Y : ∀ g, Matrix (I g) A K) :
    Matrix (Σ g, I g) (A × G) K :=
  Matrix.of fun r j => if r.1 = j.2 then Y r.1 r.2 j.1 else 0

theorem d1ThirdBlockRows_component
    {K G A : Type*} [CommSemiring K] [Fintype G] [DecidableEq G]
    {I : G → Type*} [∀ g, Fintype (I g)]
    (Y : ∀ g, Matrix (I g) A K) (x : (Σ g,I g) → K) (a : A) (g : G) :
    (d1ThirdBlockRows Y).vecMul x (a,g) =
      (Y g).vecMul (fun i => x ⟨g,i⟩) a := by
  simp only [Matrix.vecMul, dotProduct, d1ThirdBlockRows, Matrix.of_apply,
    Fintype.sum_sigma]
  rw [Finset.sum_eq_single g]
  · simp
  · intro h _ hh
    simp [hh]
  · simp

theorem d1ThirdBlockRows_injective
    {K G A : Type*} [CommSemiring K] [Fintype G] [DecidableEq G]
    {I : G → Type*} [∀ g, Fintype (I g)]
    (Y : ∀ g, Matrix (I g) A K)
    (hY : ∀ g, Function.Injective (Y g).vecMul) :
    Function.Injective (d1ThirdBlockRows Y).vecMul := by
  intro x y h
  funext r
  obtain ⟨g,i⟩ := r
  apply congrFun (hY g (funext fun a => ?_)) i
  simpa only [d1ThirdBlockRows_component] using congrFun h (a,g)

#print axioms d1ThirdBlockRows_component
#print axioms d1ThirdBlockRows_injective
end RectangularH3.FirstAxes.SixOne
