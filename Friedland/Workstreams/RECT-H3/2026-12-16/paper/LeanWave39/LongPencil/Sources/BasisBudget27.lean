import EvalAnnihilator26
import BlockBudget26

/-! Once the basis marks have been added to the coefficient base, their
    number is kept separate from the available moving-cut parameters. -/
namespace RectangularH3.FortyEight
open Set Algebra MvPolynomial
variable {K E A I B O J : Type*} [CommRing K] [Nontrivial K] [Field E]
  [Algebra K E] [FaithfulSMul K E] [Fintype A] [Fintype O] [Fintype B] [Fintype J]

set_option maxHeartbeats 400000 in
theorem basis_budget27 (D : Finset E) (z : I → A → E)
    (b : B → I) (o : O → I) (z₀ : B → A → K)
    (hb : ∀ t j, algebraMap K E (z₀ t j) = z (b t) j)
    (ha : AlgebraicIndependent K (fun q : O × A => z (o q.1) q.2))
    (p : J → MvPolynomial A (Algebra.adjoin K (D : Set E)))
    (hp : LinearIndependent E (fun j => map (algebraMap (Algebra.adjoin K (D : Set E)) E) (p j)))
    (hr : Fintype.card B < Fintype.card J)
    (hspan : ∀ i, coefRows26 z p i ∈ Submodule.span E (range fun t => coefRows26 z p (b t))) :
    Fintype.card O ≤ D.card := by
  let F := Algebra.adjoin K (D : Set E)
  let z₁ (t : B) (i : A) : F := algebraMap K F (z₀ t i)
  have hz₁ (t : B) (i : A) : algebraMap F E (z₁ t i) = z (b t) i := by
    unfold z₁
    rw [← IsScalarTower.algebraMap_apply K F E]
    exact hb t i
  obtain ⟨g,hg,hgz⟩ := eval_annihilator26 (S := F) (E := E) (I := I) (A := A) (J := J) (B := B) z p b z₁ hz₁ hp hr hspan
  exact dependent_block_budget26 (K := K) (E := E) (I := O) (A := A) D (fun i => z (o i)) ha
    (fun i hi => hg (hi.eq_zero_of_aeval_eq_zero g (hgz (o i))))

#print axioms basis_budget27
end RectangularH3.FortyEight
