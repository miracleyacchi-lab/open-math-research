import ElevenSlotDensity

namespace RectangularH3.ElevenCore
open Polynomial

abbrev FlexibleRowSlots (r : Fin 47 → Fin 3) (s : Fin 3) :=
  {p : Fin 47 × Fin 4 // r p.1 = s}

def flexibleMinor {B : ℕ} (r : Fin 47 → Fin 3)
    (slot : Fin 47 → Fin 4 → Fin B) (s : Fin 3)
    (v : Fin 47 → Fin 4 → Fin B → ℂ) :
    Matrix (FlexibleRowSlots r s) (FlexibleRowSlots r s) ℂ :=
  fun p q => v q.val.1 q.val.2 (slot p.val.1 p.val.2)

theorem flexible_minor_dense {B : ℕ} (r : Fin 47 → Fin 3)
    (slot : Fin 47 → Fin 4 → Fin B)
    (hinj : ∀ k l i j, r k = r l → slot k i = slot l j → k = l ∧ i = j)
    (s : Fin 3) :
    Dense {v : Fin 47 → Fin 4 → Fin B → ℂ | (flexibleMinor r slot s v).det ≠ 0} := by
  classical
  let w : Fin 47 → Fin 4 → Fin B → ℂ := fun k i => Pi.single (slot k i) 1
  have hw : flexibleMinor r slot s w = 1 := by
    ext p q
    by_cases h : p = q
    · subst q
      simp [flexibleMinor, w, Matrix.one_apply]
    · have hc : slot p.val.1 p.val.2 ≠ slot q.val.1 q.val.2 := by
        intro he
        obtain ⟨h1,h2⟩ := hinj _ _ _ _ (p.property.trans q.property.symm) he
        exact h (Subtype.ext (Prod.ext h1 h2))
      simp [flexibleMinor, w, Pi.single_apply, Matrix.one_apply, h, hc, Ne.symm hc]
  have hn : (flexibleMinor r slot s w).det ≠ 0 := by rw [hw]; simp
  apply dense_of_line_polynomial _ w hn
  intro v
  let A := flexibleMinor r slot s v
  let W := flexibleMinor r slot s w
  refine ⟨(A.map C + X • (W-A).map C).det, ?_⟩
  intro t
  change (evalRingHom t) (A.map C + X • (W-A).map C).det = _
  rw [← RingHom.map_det]
  congr 1
  ext i j
  simp [A,W,flexibleMinor,Matrix.map_apply,Matrix.add_apply,
    Matrix.sub_apply,Matrix.smul_apply,Pi.add_apply,Pi.sub_apply,Pi.smul_apply]

theorem flexible_all_minors_dense {B : ℕ} (r : Fin 47 → Fin 3)
    (slot : Fin 47 → Fin 4 → Fin B)
    (hinj : ∀ k l i j, r k = r l → slot k i = slot l j → k = l ∧ i = j) :
    Dense {v : Fin 47 → Fin 4 → Fin B → ℂ |
      ∀ s : Fin 3, (flexibleMinor r slot s v).det ≠ 0} := by
  apply finite_dense_open_conditions
    (fun s : Fin 3 => {v | (flexibleMinor r slot s v).det ≠ 0})
  · intro s
    apply IsOpen.preimage _ isOpen_compl_singleton
    apply Matrix.continuous_det.comp
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (continuous_apply _).comp ((continuous_apply _).comp (continuous_apply _))
  · exact flexible_minor_dense r slot hinj

theorem flexible_joint_dense {B : ℕ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V]
    (r : Fin 47 → Fin 3) (slot : Fin 47 → Fin 4 → Fin B)
    (hinj : ∀ k l i j, r k = r l → slot k i = slot l j → k = l ∧ i = j)
    (F : Fin 4 → (Fin B → ℂ) →ₗ[ℂ] V)
    (H : Fin 47 → (Fin B → ℂ) →ₗ[ℂ] V)
    (h : (⨆ i, (F i).range) = ⊤) :
    ∃ lam : ℂ, lam ≠ 0 ∧ Dense {d : Fin 47 → V |
      ∃ v : Fin 47 → Fin 4 → Fin B → ℂ,
        (∀ s : Fin 3, (flexibleMinor r slot s v).det ≠ 0) ∧
        (fun k => fourRowSum (fun i => H k + lam • F i) (v k)) = d} := by
  exact joint_lifting_dense_prescriptions F H h _
    (flexible_all_minors_dense r slot hinj)

end RectangularH3.ElevenCore
