import FiveCoreThreeSlotLeadingRelink1300
import FiveCoreSlotOpenDominanceRelink1300

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix MvPolynomial
open scoped BigOperators

variable {T I J : Type*} [Fintype J]

/-- Literal coordinates of all independent scalar-record targets, in
one shared source-slot array. -/
noncomputable def slotPrescriptionPolynomial (L : T → Matrix I J ℂ) :
    T × I → MvPolynomial (T × J) ℂ :=
  fun (s,i) => ∑ j, MvPolynomial.C (L s i j) * MvPolynomial.X (s,j)

theorem slotPrescription_surjective (L : T → Matrix I J ℂ)
    (h : ∀ s, Function.Surjective (L s).mulVec) :
    Function.Surjective (fun x : T × J → ℂ => fun p => eval x (slotPrescriptionPolynomial L p)) := by
  intro y
  choose x hx using fun s => h s (fun i => y (s,i))
  refine ⟨fun (s,j) => x s j,?_⟩
  funext p
  rcases p with ⟨s,i⟩
  simpa [slotPrescriptionPolynomial,Matrix.mulVec,dotProduct] using congrFun (hx s) i

/-- The captured lower terms, the common leading scalar, and a
nonempty independent-slot determinant open share the same source.
All record values are dense on that open, in literal joint coordinates. -/
theorem genuine_three_slot_prescription {I J T : Type*}
    [Fintype I] [Fintype J] [Fintype T]
    (F : Matrix I J ℂ) (A : T → Matrix I J ℂ)
    (hF : Function.Surjective F.mulVec)
    (g : MvPolynomial (T × J) ℂ) (hg : g ≠ 0) :
    ∃ scale : ℂ, scale ≠ 0 ∧ ∀ p : MvPolynomial (T × I) ℂ,
      (∀ z : T × J → ℂ, eval z g ≠ 0 →
        eval (fun i => eval z (slotPrescriptionPolynomial (fun t => scale • F + A t) i)) p = 0) →
      p = 0 := by
  obtain ⟨scale,hn,h⟩ := first_three_common_leading_scalar F A hF
  refine ⟨scale,hn,?_⟩
  exact dominant_slot_map_on_open (slotPrescriptionPolynomial (fun t => scale • F + A t))
    (slotPrescription_surjective _ h) g hg

#print axioms genuine_three_slot_prescription
end RectangularH3.FiveCorePoles.Cotangent
