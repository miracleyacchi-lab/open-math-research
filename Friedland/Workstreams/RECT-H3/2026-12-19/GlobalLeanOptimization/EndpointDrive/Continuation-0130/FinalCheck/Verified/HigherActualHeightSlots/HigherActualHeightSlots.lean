import FiveCoreFirstThreePhysical
import FiveCoreGenuineSlotPrescription
import FiveCoreSpareCoreMap

namespace RectangularH3.LowDeficit
open Matrix MvPolynomial RectangularH3.FiveCorePoles.Cotangent
open scoped BigOperators

variable {G : Type*} [Fintype G] {m : G → ℕ} {B h : ℕ}

abbrev higherReserveVariable (G : Type*) (m : G → ℕ) (B h : ℕ) :=
  (Σ s, Fin (m s)) × (Fin h × Fin B)

def higherReserveSlotValue (z : higherReserveVariable G m B h → ℂ) (s : G) :
    Matrix (Fin B) (Fin (m s) × Fin h) ℂ :=
  fun k (j,l) => z (⟨s,j⟩,(l,k))

/-- The same source-slot variables encode independent tuples inside
every spare row, using the given exact private-coordinate allocation. -/
noncomputable def higherReserveSlotOpen
    (e : ∀ s, Fin (m s) × Fin h ↪ Fin B) :
    MvPolynomial (higherReserveVariable G m B h) ℂ :=
  ∏ s : G, (Matrix.of (fun (i : Fin (m s) × Fin h) (j : Fin (m s) × Fin h) =>
    MvPolynomial.X ((⟨s,j.1⟩,(j.2,e s i)) : higherReserveVariable G m B h))).det

private theorem higherReserveSlotOpen_eval
    (e : ∀ s, Fin (m s) × Fin h ↪ Fin B) (z : higherReserveVariable G m B h → ℂ) :
    eval z (higherReserveSlotOpen e) =
      ∏ s : G, ((higherReserveSlotValue z s).submatrix (e s) id).det := by
  rw [higherReserveSlotOpen,map_prod]
  apply Finset.prod_congr rfl
  intro s _
  rw [(eval z).map_det,RingHom.mapMatrix_apply]
  congr 1
  apply Matrix.ext
  rintro i j
  simp [higherReserveSlotValue]

theorem higherReserveSlotOpen_nonzero (e : ∀ s, Fin (m s) × Fin h ↪ Fin B) :
    higherReserveSlotOpen e ≠ 0 := by
  classical
  let z : higherReserveVariable G m B h → ℂ :=
    fun (j,l,k) => if k = e j.1 (j.2,l) then 1 else 0
  have he (s : G) : (higherReserveSlotValue z s).submatrix (e s) id = 1 := by
    apply Matrix.ext
    intro i j
    change (if e s i = e s j then (1:ℂ) else 0) = (1 : Matrix _ _ ℂ) i j
    simp only [Matrix.one_apply]
    by_cases H : i=j
    · subst j
      simp
    · have he : e s i ≠ e s j := fun q => H ((e s).injective q)
      simp [H,he]
  have h : eval z (higherReserveSlotOpen e) = 1 := by
    rw [higherReserveSlotOpen_eval]
    simp only [he,Matrix.det_one,Finset.prod_const_one]
  intro hz
  rw [hz,map_zero] at h
  exact zero_ne_one h

theorem higherReserveSlotOpen_independent
    (e : ∀ s, Fin (m s) × Fin h ↪ Fin B) (z : higherReserveVariable G m B h → ℂ)
    (hz : eval z (higherReserveSlotOpen e) ≠ 0) (s : G) :
    Function.Injective (higherReserveSlotValue z s).mulVec := by
  classical
  rw [higherReserveSlotOpen_eval] at hz
  have hd := Finset.prod_ne_zero_iff.mp hz s (Finset.mem_univ _)
  have hi : Function.Injective ((higherReserveSlotValue z s).submatrix (e s) id).mulVec := by
    have hd' : (((higherReserveSlotValue z s).submatrix (e s) id)ᵀ).det ≠ 0 := by
      rw [Matrix.det_transpose]
      exact hd
    exact physical_inj_of_transpose_surj _
      (Matrix.mulVec_surjective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd')))
  exact original_injective_of_submatrix (higherReserveSlotValue z s) (e s) (Equiv.refl _) hi

theorem higherReserveSlotOpen_linearIndependent
    (e : ∀ s, Fin (m s) × Fin h ↪ Fin B) (z : higherReserveVariable G m B h → ℂ)
    (hz : eval z (higherReserveSlotOpen e) ≠ 0) (s : G) :
    LinearIndependent ℂ (higherReserveSlotValue z s).col := by
  apply linearIndependent_iff_injective_fintypeLinearCombination.mpr
  have he : ⇑(Fintype.linearCombination ℂ (higherReserveSlotValue z s).col) =
      (higherReserveSlotValue z s).mulVec := by
    funext w k
    rw [Fintype.linearCombination_apply,Finset.sum_apply]
    change (∑ j, w j * higherReserveSlotValue z s k j) = ∑ j, higherReserveSlotValue z s k j * w j
    simp only [mul_comm]
  rw [he]
  exact higherReserveSlotOpen_independent e z hz s

/-- Conditions used together on the original variables in the actual-height
reserve. The dense prescriptions use the SAME independent frames and
one actual spare-row map per original spare. -/
theorem higher_actual_independent_slot_prescription
    {G : Type*} [Fintype G] {m : G → ℕ} {B H h : ℕ}
    (e : ∀ s, Fin (m s) × Fin h ↪ Fin B)
    (F : Matrix (Fin H) (Fin h × Fin B) ℂ)
    (A : (Σ s, Fin (m s)) → Matrix (Fin H) (Fin h × Fin B) ℂ)
    (hF : Function.Surjective F.mulVec) :
    ∃ scale : ℂ, scale ≠ 0 ∧
      (∀ p : MvPolynomial ((Σ s, Fin (m s)) × Fin H) ℂ,
        (∀ z : higherReserveVariable G m B h → ℂ,
          (∀ s, LinearIndependent ℂ (higherReserveSlotValue z s).col) →
          eval (fun i => eval z (slotPrescriptionPolynomial (fun t => scale • F + A t) i)) p = 0) →
        p = 0) ∧
      (∀ z : higherReserveVariable G m B h → ℂ,
        (∀ s, LinearIndependent ℂ (higherReserveSlotValue z s).col) →
        ∃ Gmap : G → (Fin B → ℂ) →ₗ[ℂ] (Fin H → ℂ), ∀ s j,
          Gmap s ((higherReserveSlotValue z s).col j) =
            scale • (F.submatrix id (fun x => (j.2,x))).mulVec ((higherReserveSlotValue z s).col j)) := by
  classical
  obtain ⟨scale,hs,hd⟩ := genuine_three_slot_prescription F A hF
    (higherReserveSlotOpen e) (higherReserveSlotOpen_nonzero e)
  refine ⟨scale,hs,?_,?_⟩
  · intro p hp
    apply hd p
    intro z hz
    exact hp z (fun s => higherReserveSlotOpen_linearIndependent e z hz s)
  · intro z hz
    choose Gmap hG using fun s => spare_core_map_of_independent_slots
      ((higherReserveSlotValue z s).col) (hz s)
      (fun j => scale • (F.submatrix id (fun x => (j.2,x))).mulVec ((higherReserveSlotValue z s).col j))
    exact ⟨Gmap,hG⟩

#print axioms higher_actual_independent_slot_prescription
#print axioms higherReserveSlotOpen_nonzero
#print axioms higherReserveSlotOpen_independent
end RectangularH3.LowDeficit
