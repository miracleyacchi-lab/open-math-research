import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Data.Complex.Basic

namespace RectangularH3.LowDeficit

/-- SECOND §1 / HIGHER §1 no-discount specialization in the *raw*
pair ambient space. The first two genuine pair marks occupy
(a0,b0),(a1,b1); their four tangent arms are the actual coordinate
row/column lines. The remaining genuine radial marks contain the
outside coordinate pairs. A functional pulled back from the physical
radial quotient kills the latter automatically. -/
theorem higher_no_discount_literal_pair
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (a0 a1 : A) (b0 b1 : B)
    (ell : (A × B → ℂ) →ₗ[ℂ] ℂ)
    (hrow0 : ∀ j, ell (Pi.single (a0,j) 1) = 0)
    (hrow1 : ∀ j, ell (Pi.single (a1,j) 1) = 0)
    (hcol0 : ∀ i, ell (Pi.single (i,b0) 1) = 0)
    (hcol1 : ∀ i, ell (Pi.single (i,b1) 1) = 0)
    (hrest : ∀ i j, i ≠ a0 → i ≠ a1 → j ≠ b0 → j ≠ b1 →
      ell (Pi.single (i,j) 1) = 0) :
    ell = 0 := by
  apply (Pi.basisFun ℂ (A × B)).ext
  intro ij
  rcases ij with ⟨i,j⟩
  rw [Pi.basisFun_apply,LinearMap.zero_apply]
  by_cases h0 : i=a0
  · subst i; exact hrow0 j
  by_cases h1 : i=a1
  · subst i; exact hrow1 j
  by_cases h2 : j=b0
  · subst j; exact hcol0 i
  by_cases h3 : j=b1
  · subst j; exact hcol1 i
  exact hrest i j h0 h1 h2 h3

/-- For the genuine physical quotient, pass vanishing on the literal
raw marked pair/tangent arrays through the single quotient map. -/
theorem higher_no_discount_same_quotient
    {A B W : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [AddCommGroup W] [Module ℂ W]
    (a0 a1 : A) (b0 b1 : B)
    (F : (A × B → ℂ) →ₗ[ℂ] W) (hF : Function.Surjective F)
    (ell : W →ₗ[ℂ] ℂ)
    (hrows : ∀ j, ell (F (Pi.single (a0,j) 1))=0 ∧
      ell (F (Pi.single (a1,j) 1))=0)
    (hcols : ∀ i, ell (F (Pi.single (i,b0) 1))=0 ∧
      ell (F (Pi.single (i,b1) 1))=0)
    (hrad : ∀ i j, i≠a0 → i≠a1 → j≠b0 → j≠b1 → F (Pi.single (i,j) 1)=0) :
    ell=0 := by
  have hz := higher_no_discount_literal_pair a0 a1 b0 b1 (ell.comp F)
    (fun j => (hrows j).1) (fun j => (hrows j).2)
    (fun i => (hcols i).1) (fun i => (hcols i).2) (by
      intro i j h0 h1 h2 h3
      simp [hrad i j h0 h1 h2 h3])
  ext w
  obtain ⟨x,rfl⟩ := hF w
  exact DFunLike.congr_fun hz x

#print axioms higher_no_discount_same_quotient
#print axioms higher_no_discount_literal_pair
end RectangularH3.LowDeficit
