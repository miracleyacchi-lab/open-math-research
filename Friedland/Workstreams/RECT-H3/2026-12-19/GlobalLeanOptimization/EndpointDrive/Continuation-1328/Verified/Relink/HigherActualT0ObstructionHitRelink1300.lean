import HigherActualT0ObstructionPullbackRelink1300

namespace RectangularH3.LowDeficit
open Module MvPolynomial Matrix RectangularH3.FiveCorePoles.Cotangent

/-- A nonzero physical scalar-record obstruction is hit by the actual
independent slot choices, the common leading coefficient, and a single
spare map per row, all read using the identical source slots. -/
theorem higher_t0_obstruction_hit
    {G I K M : Type*} [Fintype G] [Fintype I] [DecidableEq I] [DecidableEq K]
    [Fintype M] {m : G → ℕ} {B H h : ℕ}
    (Bscalar : Basis (M ⊕ (Σ s, Fin (m s))) ℂ (I → K → ℂ))
    (slot : ∀ s, Fin (m s) × Fin h ↪ Fin B)
    (F : Matrix (Fin H) (Fin h × Fin B) ℂ)
    (A : (Σ s, Fin (m s)) → Matrix (Fin H) (Fin h × Fin B) ℂ)
    (hF : Function.Surjective F.mulVec)
    (p : MvPolynomial ((I × K) × Fin H) ℂ)
    (Q : (I → K → ℂ) →ₗ[ℂ] (Fin H → ℂ))
    (hmark : ∀ m, Q (Bscalar (.inl m)) = 0)
    (hp : eval (fun x => Q (thirdPureRow (Pi.single x.1.1 1) (Pi.single x.1.2 1)) x.2) p ≠ 0) :
    ∃ scale : ℂ, scale ≠ 0 ∧ ∃ z : higherReserveVariable G m B h → ℂ,
      (∀ s, LinearIndependent ℂ (higherReserveSlotValue z s).col) ∧
      (∃ Gmap : G → (Fin B → ℂ) →ₗ[ℂ] (Fin H → ℂ), ∀ s j,
        Gmap s ((higherReserveSlotValue z s).col j) =
          scale • (F.submatrix id (fun x => (j.2,x))).mulVec ((higherReserveSlotValue z s).col j)) ∧
      eval (fun x => higher_t0_load_row Bscalar
        (fun j k => eval z (slotPrescriptionPolynomial (fun t => scale • F + A t) (j,k)))
        x.1.1 (Pi.single x.1.2 1) x.2) p ≠ 0 := by
  classical
  obtain ⟨scale,hs,hd,hG⟩ := higher_actual_independent_slot_prescription slot F A hF
  refine ⟨scale,hs,?_⟩
  let P := bind₁ (higher_t0_obstruction_cells Bscalar) p
  have hP : P ≠ 0 := higher_t0_obstruction_pullback Bscalar p Q hmark hp
  have hhit : ∃ z : higherReserveVariable G m B h → ℂ,
      (∀ s, LinearIndependent ℂ (higherReserveSlotValue z s).col) ∧
      eval (fun i => eval z (slotPrescriptionPolynomial (fun t => scale • F + A t) i)) P ≠ 0 := by
    by_contra hn
    apply hP
    apply hd P
    intro z hi
    by_contra hz
    exact hn ⟨z,hi,hz⟩
  obtain ⟨z,hz,hv⟩ := hhit
  refine ⟨z,hz,hG z hz,?_⟩
  have he : eval (fun i => eval z (slotPrescriptionPolynomial (fun t => scale • F + A t) i)) P =
      eval (fun x => higher_t0_load_row Bscalar
        (fun j k => eval z (slotPrescriptionPolynomial (fun t => scale • F + A t) (j,k)))
        x.1.1 (Pi.single x.1.2 1) x.2) p := by
    let w : ((Σ s, Fin (m s)) × Fin H) → ℂ :=
      fun i => eval z (slotPrescriptionPolynomial (fun t => scale • F + A t) i)
    change eval₂Hom (RingHom.id ℂ) w (bind₁ (higher_t0_obstruction_cells Bscalar) p) = _
    rw [eval₂Hom_bind₁]
    change eval (fun i => eval w (higher_t0_obstruction_cells Bscalar i)) p = _
    simp only [higher_t0_obstruction_cell_eval,w]
  exact he ▸ hv

#print axioms higher_t0_obstruction_hit
end RectangularH3.LowDeficit
