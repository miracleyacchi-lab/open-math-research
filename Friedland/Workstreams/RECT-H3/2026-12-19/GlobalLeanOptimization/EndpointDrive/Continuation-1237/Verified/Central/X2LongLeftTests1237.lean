import X2LongLiteralCofactor1237

namespace RectangularH3.X2
open Polynomial Matrix
open scoped BigOperators

/-- Convert the literal left-kernel evaluation tests of §8.26 into the
polynomial-image assertion used for the coefficient comparison in §8.27.
The matrix, knot labels, and polynomial vector are the same throughout. -/
theorem long_of_literal_left_tests1237 {k I H : Type*} [Field k]
    [Fintype I] [DecidableEq I] [Fintype H]
    (J : Matrix I I k[X]) (F : I → k[X]) (t : H → k) (Z : H → I → k)
    (ht : Function.Injective t) (hdet : J.det ≠ 0)
    (hfac : J.det ∣ (Finset.univ.prod (fun h : H => Polynomial.X - Polynomial.C (t h))))
    (hroot : ∀ h, eval (t h) J.det = 0)
    (hleft : ∀ h (v : I → k), v ᵥ* (J.map (eval (t h))) = 0 →
      ∃ s : k, v = s • Z h)
    (hTest : ∀ h, Z h ⬝ᵥ (fun j => eval (t h) (F j)) = 0) :
    ∃ G : I → k[X], J.mulVec G = F := by
  classical
  refine long_literal_cofactor1237 J F t ht hdet hfac ?_
  intro h i
  let E := evalRingHom (t h)
  let A : Matrix I I k := J.map E
  have hdetA : A.det = 0 := by
    change (E.mapMatrix J).det = 0
    rw [← E.map_det]
    exact hroot h
  have hmul : A.adjugate * A = 0 := by rw [Matrix.adjugate_mul,hdetA,zero_smul]
  have hrow : (A.adjugate i) ᵥ* A = 0 := by
    funext j
    simpa only [Matrix.vecMul, Matrix.mul_apply, dotProduct, Pi.zero_apply, Matrix.zero_apply]
      using congrFun (congrFun hmul i) j
  obtain ⟨s,hs⟩ := hleft h (A.adjugate i) hrow
  change E (J.adjugate.mulVec F i) = 0
  rw [RingHom.map_mulVec, show J.adjugate.map E = A.adjugate from E.map_adjugate J]
  rw [Matrix.mulVec, hs, smul_dotProduct]
  change s • (Z h ⬝ᵥ (fun j => eval (t h) (F j))) = 0
  rw [hTest h,smul_zero]

#print axioms long_of_literal_left_tests1237
end RectangularH3.X2
