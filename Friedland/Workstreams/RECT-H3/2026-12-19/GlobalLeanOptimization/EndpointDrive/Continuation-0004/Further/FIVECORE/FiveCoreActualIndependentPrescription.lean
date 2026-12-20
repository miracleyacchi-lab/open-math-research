import FiveCoreIndependentSlotOpen
import FiveCoreGenuineSlotPrescription

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix MvPolynomial

/-- Conditions used together on the original variables in the three-slot
reserve. The dense prescriptions use the SAME independent frames and
one actual spare-row map per original spare. -/
theorem actual_independent_three_slot_prescription
    {G : Type*} [Fintype G] {m : G → ℕ} {B H : ℕ}
    (e : ∀ s, Fin (m s) × Fin 3 ↪ Fin B)
    (F : Matrix (Fin H) (Fin 3 × Fin B) ℂ)
    (A : (Σ s, Fin (m s)) → Matrix (Fin H) (Fin 3 × Fin B) ℂ)
    (hF : Function.Surjective F.mulVec) :
    ∃ scale : ℂ, scale ≠ 0 ∧
      (∀ p : MvPolynomial ((Σ s, Fin (m s)) × Fin H) ℂ,
        (∀ z : reserveVariable G m B → ℂ,
          (∀ s, LinearIndependent ℂ (reserveSlotValue z s).col) →
          eval (fun i => eval z (slotPrescriptionPolynomial (fun t => scale • F + A t) i)) p = 0) →
        p = 0) ∧
      (∀ z : reserveVariable G m B → ℂ,
        (∀ s, LinearIndependent ℂ (reserveSlotValue z s).col) →
        ∃ Gmap : G → (Fin B → ℂ) →ₗ[ℂ] (Fin H → ℂ), ∀ s j,
          Gmap s ((reserveSlotValue z s).col j) =
            scale • (F.submatrix id (fun x => (j.2,x))).mulVec ((reserveSlotValue z s).col j)) := by
  classical
  obtain ⟨scale,hs,hd⟩ := genuine_three_slot_prescription F A hF
    (reserveSlotOpen e) (reserveSlotOpen_nonzero e)
  refine ⟨scale,hs,?_,?_⟩
  · intro p hp
    apply hd p
    intro z hz
    exact hp z (fun s => reserveSlotOpen_linearIndependent e z hz s)
  · intro z hz
    choose Gmap hG using fun s => spare_core_map_of_independent_slots
      ((reserveSlotValue z s).col) (hz s)
      (fun j => scale • (F.submatrix id (fun x => (j.2,x))).mulVec ((reserveSlotValue z s).col j))
    exact ⟨Gmap,hG⟩

#print axioms actual_independent_three_slot_prescription
end RectangularH3.FiveCorePoles.Cotangent
