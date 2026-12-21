import SharedSpineFirstAffinePhysical
import SharedSpineFixedPAffineFreeze
import SharedSpineFixedPAffineAfterShiftRelink1159
import SharedSpineFixedPShiftLengths
import SharedSpineFixedPShiftMatrixReferenceRelink1159
import SharedSpineFixedPDirectnessReindexRelink1159

namespace RectangularH3.SharedSpine
open Matrix LinearMap Module MvPolynomial
variable {K B D : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [Fintype D] [DecidableEq D] [Nonempty D] [DecidableEq B]
variable {b₀ k f d : ℕ}

set_option maxHeartbeats 900000 in
/-- One original affine chart point simultaneously realizes the first
companion shear, its literal P, all genuine later pencils and Q.
Every later new row has an actual eigenbasis relative to the first row's A₁. -/
theorem normalAffine_original_first_and_all_later_Q_separated
    {G : Type} [Fintype G]
    (batch : Fin k → B) (first : B) (g : G → B)
    (hgLater : ∀ j, g j ≠ first) (hg : ∀ j, Nonempty (ActualBatchLabels batch (g j)))
    (hd : Fintype.card D = d)
    (hWidth : ∀ j, d * Fintype.card (ActualBatchLabels batch (g j)) ≤ b₀)
    (sel : FirstAffineRows batch first d ↪ Fin b₀)
    (r : FirstAffineRows batch first d → Dual K (Fin b₀ → K))
    (θ : FirstAffineRows batch first d → Dual K (D → K))
    (hr : LinearIndependent K r)
    (F₁ : (Fin b₀ → K) →ₗ[K] (Fin b₀ → K) × (D → K))
    (hP₀ : Function.Surjective ((LinearMap.snd K _ _).comp F₁))
    (Q : MvPolynomial (NormalFrameAffineVars b₀ k f d D) K) (hQ : Q ≠ 0) :
    ∃ (E₁ : Dual K (Fin b₀ → K) ≃ₗ[K] Dual K (Fin b₀ → K))
      (C₁ : Dual K (Fin b₀ → K) →ₗ[K] Dual K (D → K))
      (x : NormalFrameAffineVars b₀ k f d D → K)
      (P : Matrix D (Fin b₀) K) (A₁ : Matrix (Fin b₀) (Fin b₀) K),
      P = ((LinearMap.snd K _ _).comp (firstBatchChangedRow E₁ C₁ F₁)).toMatrix' ∧
      A₁ = ((LinearMap.fst K _ _).comp (firstBatchChangedRow E₁ C₁ F₁)).toMatrix' ∧
      eval x Q ≠ 0 ∧
      (∀ t, x (firstAffineFrameVar batch first t) =
          t.2.elim (fun j => E₁ (r t.1) (Pi.single j 1))
            (fun j => (θ t.1 + C₁ (r t.1)) (Pi.single j 1))) ∧
      ∃ lam : ∀ j, ActualBatchLabels batch (g j) → K,
      (∀ j, Function.Injective (lam j)) ∧
      ∀ j, ∃ (A : Matrix (Fin b₀) (Fin b₀) K)
        (E : Matrix (Fin b₀) (ActualBatchCoreRows batch (g j) d) K),
        ((normalAffineBatchZ (f := f) (D := D) batch (g j)).map (eval x) * E).det ≠ 0 ∧
        (normalAffineBatchZ (f := f) (D := D) batch (g j)).map (eval x) * A +
          (normalAffineBatchTheta (b₀ := b₀) (f := f) batch (g j)).map (eval x) * P =
            Matrix.diagonal (fun u : ActualBatchCoreRows batch (g j) d => lam j u.1) *
              (normalAffineBatchZ (f := f) (D := D) batch (g j)).map (eval x) ∧
        (∀ i, Function.Injective (fixedPBatchPencil P (lam j i) A).mulVec) ∧
        Function.Injective (fixedPDirectnessMatrix P (lam j) A).mulVec ∧
        ∃ (μ : Fin b₀ → K) (v : Basis (Fin b₀) K (Fin b₀ → K)),
          Function.Injective μ ∧ ∀ i, (A - A₁) *ᵥ v i = μ i • v i := by
  classical
  let : Infinite K := Infinite.of_injective (fun n : ℕ => (n : K)) Nat.cast_injective
  obtain ⟨E₁,C₁,x₀,hx₀,hP,hFirst⟩ :=
    firstAffine_physical_shear_Q_safe batch first sel r θ hr F₁ hP₀ Q hQ
  let P := ((LinearMap.snd K _ _).comp (firstBatchChangedRow E₁ C₁ F₁)).toMatrix'
  let A₁ := ((LinearMap.fst K _ _).comp (firstBatchChangedRow E₁ C₁ F₁)).toMatrix'
  let T j := Fintype.card (ActualBatchLabels batch (g j))
  let el j := Fintype.equivFin (ActualBatchLabels batch (g j))
  let lam j (i : ActualBatchLabels batch (g j)) := ((el j i).val : K)
  have hShift (j : G) : ∃ A : Matrix (Fin b₀) (Fin b₀) K,
      (∀ i, Function.Injective (fixedPBatchPencil P (lam j i) A).mulVec) ∧
      Function.Injective (fixedPDirectnessMatrix P (lam j) A).mulVec := by
    have ht : 0 < T j := @Fintype.card_pos _ _ (hg j)
    obtain ⟨n,hn,⟨e⟩⟩ := fixedP_literal_lengths_and_core (K := K) (D := D) b₀ (T j)
      ht (by rw [hd]; exact hWidth j)
    let ls (i : Fin (T j)) : K := i.val
    have hls : Function.Injective ls := fun i j h => Fin.ext (Nat.cast_injective h)
    have hPs : Function.Surjective P.mulVec := by
      change Function.Surjective P.toLin'
      simp only [P, Matrix.toLin'_toMatrix']
      exact hP
    obtain ⟨A,hRank,hDir⟩ := fixedP_actual_shift_matrix_reference n ls hls hn e P hPs
    refine ⟨A,fun i => hRank (el j i),?_⟩
    exact fixedP_directness_reindex P ls A (el j) hDir
  let Qf := normalAffineFreezeQ batch first x₀ Q
  obtain ⟨u,hu,hRows⟩ := normalAffine_actual_fixedP_after_shift batch g hd P A₁ lam hShift Qf
    (normalAffineFreezeQ_ne_zero batch first x₀ Q hx₀)
  let x := normalAffineFrozenAssignment batch first x₀ u
  have hx : eval x Q ≠ 0 := by simpa only [Qf, x, normalAffineFreezeQ_eval] using hu
  have hFirst' t : x (firstAffineFrameVar batch first t) = x₀ (firstAffineFrameVar batch first t) := by
    change normalAffineFrozenAssignment batch first x₀ u
      (Sum.inr (Sum.inl (t.1.1.val,t.2,t.1.2))) = x₀ (Sum.inr (Sum.inl (t.1.1.val,t.2,t.1.2)))
    simp [normalAffineFrozenAssignment,normalAffineLaterVariable,t.1.1.property]
  have hZ (j) : (normalAffineBatchZ (f := f) (D := D) batch (g j)).map (eval x) =
      (normalAffineBatchZ (f := f) (D := D) batch (g j)).map (eval u) := by
    ext ⟨i,l⟩ a
    change eval x (X (Sum.inr (Sum.inl (i.val, Sum.inl a, l)))) =
      eval u (X (Sum.inr (Sum.inl (i.val, Sum.inl a, l))))
    simp only [eval_X]
    exact normalAffineFrozenAssignment_laterH batch first x₀ u _ (i.property.trans_ne (hgLater j)) _ _
  have hΘ (j) : (normalAffineBatchTheta (b₀ := b₀) (f := f) batch (g j)).map (eval x) =
      (normalAffineBatchTheta (b₀ := b₀) (f := f) batch (g j)).map (eval u) := by
    ext ⟨i,l⟩ a
    change eval x (X (Sum.inr (Sum.inl (i.val, Sum.inr a, l)))) =
      eval u (X (Sum.inr (Sum.inl (i.val, Sum.inr a, l))))
    simp only [eval_X]
    exact normalAffineFrozenAssignment_laterH batch first x₀ u _ (i.property.trans_ne (hgLater j)) _ _
  refine ⟨E₁,C₁,x,P,A₁,rfl,rfl,hx,fun t => (hFirst' t).trans (hFirst t),lam,?_,?_⟩
  · intro j x y he
    exact (el j).injective (Fin.ext (Nat.cast_injective he))
  · intro j
    rw [hZ, hΘ]
    exact hRows j

#print axioms normalAffine_original_first_and_all_later_Q_separated
end RectangularH3.SharedSpine
