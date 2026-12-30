import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/- Generic exact row-annihilation bridge. The two coefficients are frozen
   independently per private row after choosing a true orbital record.
   Their row is polynomial in the actual raw factors at ALL parameter
   evaluations. This does not assert a common-dx raw alias bank. -/
namespace RectangularH3.FBOriginalV24
open scoped BigOperators
open MvPolynomial
variable {K A B X I : Type*} [CommRing K] [Fintype A] [Fintype B]

/-- The actual value of a private record row in the owner's whole true arm. -/
def ownerRow (x : A→K) (y : B→K) (dx : A→K) (dy : B→K) : A×B→K :=
  fun j => x j.1 * dy j.2 + dx j.1 * y j.2

/-- Exact annihilation under the two physical owner-arm equations, allowing
    any fixed row-specific direction choices (no artificially coupled dx). -/
theorem ownerRow_annihilates (x : A→K) (y : B→K) (dx : A→K) (dy : B→K)
    (z : A×B→K)
    (hx : ∀ j : B, (∑ i : A, x i*z (i,j))=0)
    (hy : ∀ i : A, (∑ j : B, y j*z (i,j))=0) :
    (∑ j : A×B, ownerRow x y dx dy j*z j)=0 := by
  classical
  have hx' : (∑ j : B, ∑ i : A, (x i*dy j)*z (i,j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    calc
      (∑ i : A, (x i*dy j)*z (i,j)) = dy j*(∑ i : A, x i*z (i,j)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ac_rfl
      _=0 := by rw [hx, mul_zero]
  have hy' : (∑ i : A, ∑ j : B, (dx i*y j)*z (i,j)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    calc
      (∑ j : B, (dx i*y j)*z (i,j)) = dx i*(∑ j : B, y j*z (i,j)) := by rw [Finset.mul_sum]; simp only [mul_assoc]
      _=0 := by rw [hy,mul_zero]
  have first : (∑ i : A, ∑ j : B, (x i*dy j)*z (i,j))=0 := by
    rw [Finset.sum_comm]
    exact hx'
  simp only [Fintype.sum_prod_type,ownerRow,add_mul,Finset.sum_add_distrib,first,hy',add_zero]

/-- Frozen true row-specific coefficients yield an actual polynomial row
    in the original raw product variables. -/
noncomputable def ownerRowPoly (x : I→A→MvPolynomial X K) (y : I→B→MvPolynomial X K)
    (i : I) (dx : A→K) (dy : B→K) : A×B→MvPolynomial X K :=
  fun j => x i j.1 * C (dy j.2) + C (dx j.1) * y i j.2

omit [Fintype A] [Fintype B] in
theorem ownerRowPoly_eval (x : I→A→MvPolynomial X K) (y : I→B→MvPolynomial X K)
    (u : X→K) (i : I) (dx : A→K) (dy : B→K) (j : A×B) :
    MvPolynomial.eval u (ownerRowPoly x y i dx dy j) =
      ownerRow (fun a=>MvPolynomial.eval u (x i a)) (fun b=>MvPolynomial.eval u (y i b)) dx dy j := by
  simp [ownerRowPoly,ownerRow]

/-- The physically shared off-diagonal cell is literal, not an independent
    fictitious copy; its polynomial pairs the original two marked factors. -/
noncomputable def sharedRowPoly (x : I→A→MvPolynomial X K) (y : I→B→MvPolynomial X K)
    (i j : I) : A×B→MvPolynomial X K := fun k => x i k.1 * y j k.2

theorem sharedRowPoly_annihilates_first
    (x : I→A→MvPolynomial X K) (y : I→B→MvPolynomial X K)
    (u : X→K) (i j : I) (z : A×B→K)
    (hx : ∀ b : B, (∑ a : A,MvPolynomial.eval u (x i a)*z (a,b))=0) :
    (∑ k : A×B, MvPolynomial.eval u (sharedRowPoly x y i j k)*z k)=0 := by
  have h := ownerRow_annihilates (fun a=>MvPolynomial.eval u (x i a)) (fun _=>0)
    (fun _=>0) (fun b=>MvPolynomial.eval u (y j b)) z hx (by simp)
  simpa [sharedRowPoly,ownerRow] using h

theorem sharedRowPoly_annihilates_second
    (x : I→A→MvPolynomial X K) (y : I→B→MvPolynomial X K)
    (u : X→K) (i j : I) (z : A×B→K)
    (hy : ∀ a : A, (∑ b : B,MvPolynomial.eval u (y j b)*z (a,b))=0) :
    (∑ k : A×B, MvPolynomial.eval u (sharedRowPoly x y i j k)*z k)=0 := by
  have h := ownerRow_annihilates (fun _=>0) (fun b=>MvPolynomial.eval u (y j b))
    (fun a=>MvPolynomial.eval u (x i a)) (fun _=>0) z (by simp) hy
  simpa [sharedRowPoly,ownerRow] using h

#print axioms ownerRow_annihilates
#print axioms ownerRowPoly_eval
#print axioms sharedRowPoly_annihilates_first
#print axioms sharedRowPoly_annihilates_second
end RectangularH3.FBOriginalV24
