import FortyEightMinorBalance
import Mathlib.Analysis.Complex.Basic

/-! Compact coefficients retaining the balanced minor inequalities at
specializations. The finite choice of a maximizing basis may vary with the
subset of labels. -/
namespace RectangularH3.FortyEight
variable {X I J : Type*} [TopologicalSpace X] {N ρ : ℕ}

theorem minor_continuous (t : Fin ρ ↪ Fin N) :
    Continuous (fun v : Fin N → Fin ρ → ℂ => minorDet (Matrix.of v) t) := by
  simp only [minorDet,Matrix.det_apply',Matrix.submatrix_apply,
    Matrix.of_apply,id_eq]
  apply continuous_finsetSum
  intro σ _
  apply Continuous.const_mul
  apply continuous_finsetProd
  intro i _
  exact continuous_apply_apply _ _

theorem maximal_closed :
    IsClosed {v : Fin N → Fin ρ → ℂ | MaximalBases (Matrix.of v)} := by
  unfold MaximalBases
  rw [Set.ofPred_and, Set.ofPred_forall, Set.ofPred_forall]
  refine (isClosed_iInter fun t => isClosed_le
    (Complex.continuous_normSq.comp (minor_continuous t)) continuous_const).inter ?_
  apply isClosed_iInter
  intro S
  rw [Set.ofPred_exists]
  apply isClosed_iUnion_of_finite
  intro t
  rw [Set.ofPred_and]
  exact (isClosed_eq (Complex.continuous_normSq.comp
    (minor_continuous t)) continuous_const).inter isClosed_const

theorem entry_box_compact :
    IsCompact {v : I → J → ℂ | ∀ i j, Complex.normSq (v i j) ≤ 1} := by
  have hb : IsCompact {z : ℂ | Complex.normSq z ≤ 1} := by
    have he : {z : ℂ | Complex.normSq z ≤ 1} = Metric.closedBall 0 1 := by
      ext z
      simp only [Set.mem_ofPred_eq,Metric.mem_closedBall,dist_zero_right,
        Complex.normSq_eq_norm_sq]
      exact sq_le_one_iff₀ (norm_nonneg z)
    rw [he]
    exact isCompact_closedBall _ _
  exact isCompact_pi_infinite (s := fun _ : I => {u : J → ℂ | ∀ j, Complex.normSq (u j) ≤ 1})
    fun _ => isCompact_pi_infinite (s := fun _ : J => {z : ℂ | Complex.normSq z ≤ 1}) fun _ => hb

theorem balanced_compact :
    IsCompact {v : Fin N → Fin ρ → ℂ |
      MaximalBases (Matrix.of v) ∧ ∀ i j, Complex.normSq (v i j) ≤ 1} := by
  rw [Set.ofPred_and,Set.inter_comm]
  exact entry_box_compact.inter_right maximal_closed

theorem compact_exists_closed {Y : Type*} [TopologicalSpace Y]
    (D : Set Y) (hd : IsCompact D) (P : X → Y → Prop)
    (h : IsClosed {u : X × Y | P u.1 u.2}) :
    IsClosed {x : X | ∃ y ∈ D, P x y} := by
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hd
  have hh : IsClosed {u : X × D | P u.1 u.2.val} :=
    h.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have he : {x : X | ∃ y ∈ D, P x y} = Prod.fst '' {u : X × D | P u.1 u.2.val} := by
    ext x
    constructor
    · rintro ⟨y,hy,he⟩
      exact ⟨(x,⟨y,hy⟩),he,rfl⟩
    · rintro ⟨⟨x,y⟩,he,rfl⟩
      exact ⟨y.val,y.property,he⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hh

#print axioms compact_exists_closed
#print axioms minor_continuous
#print axioms maximal_closed
#print axioms entry_box_compact
#print axioms balanced_compact
end RectangularH3.FortyEight
