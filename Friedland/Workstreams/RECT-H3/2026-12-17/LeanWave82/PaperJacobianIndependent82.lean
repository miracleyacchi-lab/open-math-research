import PaperGradientDegree82
import PaperDerivationChain82
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-! A separating family of actual derivations forces algebraic independence.
This is a characteristic-zero Jacobian criterion, over the actual target
field or domain, not a count of abstract ambient dimensions. -/
namespace RectangularH3.Paper
open MvPolynomial
open scoped BigOperators
universe u
variable {K B J T : Type u} [Field K] [CharZero K] [CommRing B] [Nontrivial B]
    [Algebra K B] [Fintype J]

theorem independent_of_derivations82 (D : T → Derivation K B B) (f : J → B)
    (hker : ∀ u : J → B, (∀ t, (∑ j, u j * D t (f j)) = 0) → u = 0) :
    AlgebraicIndependent K f := by
  classical
  rw [algebraicIndependent_iff]
  intro p hp
  by_contra hpz
  let rel (n : ℕ) := ∃ q : MvPolynomial J K, q ≠ 0 ∧ aeval f q = 0 ∧ q.totalDegree=n
  have hex : ∃ n, rel n := ⟨p.totalDegree,p,hpz,hp,rfl⟩
  obtain ⟨q,hq,hq0,hdeg⟩ := Nat.find_spec hex
  have hdiff : (fun j => aeval f (pderiv j q)) = 0 :=
    hker _ fun t => gradient_killed82 (D t) f q hq0
  have hz (j : J) : pderiv j q = 0 := by
    by_contra hne
    have h' : rel (pderiv j q).totalDegree :=
      ⟨pderiv j q,hne,congrFun hdiff j,rfl⟩
    have hl := Nat.find_min' hex h'
    have ht := derivative_degree_lt82 q j hne
    omega
  have hqc := all_partials_zero82 q hz
  have h0 : algebraMap K B (coeff 0 q) = 0 := by
    simpa [← MvPolynomial.aeval_C f (coeff 0 q),← hqc] using hq0
  have h0' := (algebraMap K B).injective (h0.trans (map_zero _).symm)
  exact hq (hqc.trans (by rw [h0',map_zero]))

#print axioms independent_of_derivations82
end RectangularH3.Paper
