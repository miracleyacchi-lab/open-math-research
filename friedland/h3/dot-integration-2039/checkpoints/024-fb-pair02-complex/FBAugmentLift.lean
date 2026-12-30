import FBAugmentMatrix
import ModularLift
open Matrix
open scoped BigOperators
namespace RectangularH3.FBOriginalV24

variable {R K N U D P H : Type*} [CommRing R] [CommRing K]
variable [DecidableEq N] [DecidableEq D]

/-- Entrywise ring map of the physical sparse coefficient matrix commutes
    with constructing the augmented coefficient matrix: no synthesized rows. -/
theorem augmentMatrix_map (f : R →+* K)
    (A : Matrix N U R) (B : Matrix P D R) (C : H → Matrix N D R) :
    (augmentMatrix A B C).map f =
       augmentMatrix (A.map f) (B.map f) (fun h => (C h).map f) := by
  ext nd i
  rcases nd with ⟨n,d⟩
  rcases i with ⟨u,d'⟩ | (⟨n',p⟩|h)
  · by_cases e : d=d' <;> simp [augmentMatrix,e]
  · by_cases e : n=n' <;> simp [augmentMatrix,e]
  · rfl

variable [Fintype N] [Fintype U] [Fintype D] [Fintype P] [Fintype H]

/-- Actual characteristic-zero transfer for the same integral augmentation
    formula; the modular kernel/quotient matrices need NOT be lifted. -/
theorem augmentFormula_lift_int {p : Nat} [Nontrivial (ZMod p)]
    {F : Type*} [Field F] [CharZero F]
    (A : Matrix N U Int) (B : Matrix P D Int) (C : H → Matrix N D Int)
    (onto : ∀ R : Matrix N D (ZMod p),
      ∃ X : Matrix U D (ZMod p), ∃ Y : Matrix N P (ZMod p), ∃ l : H → ZMod p,
        A.map (Int.castRingHom (ZMod p))*X + Y*B.map (Int.castRingHom (ZMod p)) +
        (∑ i,l i • (C i).map (Int.castRingHom (ZMod p))) = R) :
    ∀ R : Matrix N D F, ∃ X : Matrix U D F, ∃ Y : Matrix N P F, ∃ l : H → F,
        A.map (Int.castRingHom F)*X + Y*B.map (Int.castRingHom F) +
        (∑ i,l i • (C i).map (Int.castRingHom F))=R := by
  have hmod := augmentMatrix_surjective
    (A.map (Int.castRingHom (ZMod p))) (B.map (Int.castRingHom (ZMod p)))
    (fun i => (C i).map (Int.castRingHom (ZMod p))) onto
  rw [←augmentMatrix_map] at hmod
  have hF : Function.Surjective ((augmentMatrix A B C).map (Int.castRingHom F)).mulVec :=
    RectangularH3.int_matrix_surjective_of_mod (augmentMatrix A B C) hmod
  rw [augmentMatrix_map] at hF
  exact augmentMatrix_formula_of_surjective _ _ _ hF

#print axioms augmentMatrix_map
#print axioms augmentFormula_lift_int
end RectangularH3.FBOriginalV24
