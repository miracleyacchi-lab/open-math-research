import ElevenJointLiftingDense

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

/-- Capacity alone supplies a collision-free coordinate assignment. -/
theorem flexible_four_slot_allocation
    (b : ℕ) (hb : 70 ≤ b) (r : Fin 47 → Fin 3)
    (hcap : ∀ s : Fin 3,
      (Finset.univ.filter (fun k : Fin 47 => r k = s)).card ≤ (b - 6) / 4) :
    ∃ slot : Fin 47 → Fin 4 → Fin (b - 6),
      ∀ k l i j, r k = r l → slot k i = slot l j → k = l ∧ i = j := by
  classical
  have he : ∀ s : Fin 3,
      Nonempty (({k : Fin 47 // r k = s} × Fin 4) ↪ Fin (b - 6)) := by
    intro s
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_prod, Fintype.card_subtype, Fintype.card_fin, Fintype.card_fin]
    exact (Nat.mul_le_mul_right 4 (hcap s)).trans (Nat.div_mul_le_self (b - 6) 4)
  let e : ∀ s : Fin 3, ({k : Fin 47 // r k = s} × Fin 4) ↪ Fin (b - 6) :=
    fun s => Classical.choice (he s)
  refine ⟨fun k i => e (r k) (⟨k, rfl⟩, i), ?_⟩
  intro k l i j hrl hslot
  have hcast : ∀ (s : Fin 3) (hs : r l = s),
      e (r l) (⟨l, rfl⟩, j) = e s (⟨l, hs⟩, j) := by
    intro s hs
    subst s
    rfl
  rw [hcast (r k) hrl.symm] at hslot
  have hpair := (e (r k)).injective hslot
  exact ⟨congrArg (fun p => p.1.val) hpair, congrArg Prod.snd hpair⟩

theorem flexible_minor_independent {B : ℕ}
    (r : Fin 47 → Fin 3) (slot : Fin 47 → Fin 4 → Fin B)
    (s : Fin 3) (v : Fin 47 → Fin 4 → Fin B → ℂ)
    (hd : (flexibleMinor r slot s v).det ≠ 0) :
    LinearIndependent ℂ (fun p : FlexibleRowSlots r s => v p.val.1 p.val.2) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg q
  let M := flexibleMinor r slot s v
  have hz : M.mulVec g = 0 := by
    funext p
    have h := congrFun hg (slot p.val.1 p.val.2)
    simpa [M, flexibleMinor, Matrix.mulVec, dotProduct, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm] using h
  have h := congrArg (fun z => M⁻¹.mulVec z) hz
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hd),
    Matrix.one_mulVec, Matrix.mulVec_zero] at h
  exact congrFun h q

theorem eleven_flexible_dense_prescriptions
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V]
    (b : ℕ) (hb : 70 ≤ b) (r : Fin 47 → Fin 3)
    (hcap : ∀ s : Fin 3,
      (Finset.univ.filter (fun k : Fin 47 => r k = s)).card ≤ (b - 6) / 4)
    (F : Fin 4 → (Fin (b - 6) → ℂ) →ₗ[ℂ] V)
    (H : Fin 47 → (Fin (b - 6) → ℂ) →ₗ[ℂ] V)
    (h : (⨆ i, (F i).range) = ⊤) :
    ∃ lam : ℂ, lam ≠ 0 ∧ Dense {d : Fin 47 → V |
      ∃ v : Fin 47 → Fin 4 → Fin (b - 6) → ℂ,
        (∀ s : Fin 3, LinearIndependent ℂ
          (fun p : FlexibleRowSlots r s => v p.val.1 p.val.2)) ∧
        (fun k => fourRowSum (fun i => H k + lam • F i) (v k)) = d} := by
  obtain ⟨slot, hinj⟩ := flexible_four_slot_allocation b hb r hcap
  obtain ⟨lam, hn, hd⟩ := flexible_joint_dense r slot hinj F H h
  refine ⟨lam, hn, hd.mono ?_⟩
  rintro d ⟨v, hv, he⟩
  exact ⟨v, fun s => flexible_minor_independent r slot s v (hv s), he⟩

end RectangularH3.ElevenCore
