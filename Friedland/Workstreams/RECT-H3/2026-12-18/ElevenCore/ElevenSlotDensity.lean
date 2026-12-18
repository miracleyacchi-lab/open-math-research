import ElevenSlotWitness

namespace RectangularH3.ElevenCore
open Polynomial

theorem slotMinor_dense (B T : ℕ) (hB : 4*T ≤ B)
    (hT : 47 ≤ 3*T) (r : Fin 3) :
    Dense {v : Fin 47 → Fin 4 → Fin B → ℂ |
      (slotMinor B T hB hT r v).det ≠ 0} := by
  classical
  apply dense_of_line_polynomial _ (slotWitness B T hB hT)
    (slotMinor_witness_nonzero B T hB hT r)
  intro v
  let A := slotMinor B T hB hT r v
  let W := slotMinor B T hB hT r (slotWitness B T hB hT)
  refine ⟨(A.map C + X • (W-A).map C).det, ?_⟩
  intro t
  change (evalRingHom t) (A.map C + X • (W-A).map C).det = _
  rw [← RingHom.map_det]
  congr 1
  ext i j
  simp [A,W,slotMinor,Matrix.map_apply,Matrix.add_apply,
    Matrix.sub_apply,Matrix.smul_apply,Pi.add_apply,Pi.sub_apply,Pi.smul_apply]

theorem all_slot_minors_dense (B T : ℕ) (hB : 4*T ≤ B)
    (hT : 47 ≤ 3*T) :
    Dense {v : Fin 47 → Fin 4 → Fin B → ℂ |
      ∀ r : Fin 3, (slotMinor B T hB hT r v).det ≠ 0} := by
  apply finite_dense_open_conditions
    (fun r : Fin 3 => {v | (slotMinor B T hB hT r v).det ≠ 0})
  · intro r
    apply IsOpen.preimage _ isOpen_compl_singleton
    apply Matrix.continuous_det.comp
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (continuous_apply _).comp ((continuous_apply _).comp (continuous_apply _))
  · exact slotMinor_dense B T hB hT

theorem eleven_dense_lifts (b : ℕ) (hb : 70 ≤ b)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V]
    (F : Fin 4 → (Fin (b-6) → ℂ) →ₗ[ℂ] V)
    (G : Fin 47 → (Fin (b-6) → ℂ) →ₗ[ℂ] V)
    (h : (⨆ i, (F i).range) = ⊤) :
    ∃ lam : ℂ, lam ≠ 0 ∧ Dense {c : Fin 47 → V |
      ∃ v : Fin 47 → Fin 4 → Fin (b-6) → ℂ,
        (∀ r : Fin 3, (slotMinor (b-6) ((b-6)/4)
          (fourSlots_capacity b hb).1 (fourSlots_capacity b hb).2.2 r v).det ≠ 0) ∧
        (fun j => fourRowSum (fun i => G j + lam • F i) (v j)) = c} := by
  exact joint_lifting_dense_prescriptions F G h _
    (all_slot_minors_dense _ _ (fourSlots_capacity b hb).1
      (fourSlots_capacity b hb).2.2)

end RectangularH3.ElevenCore
