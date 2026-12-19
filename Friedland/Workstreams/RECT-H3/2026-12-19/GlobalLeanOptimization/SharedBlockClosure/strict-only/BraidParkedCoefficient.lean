import BraidModBridge
import Mathlib.LinearAlgebra.Matrix.Block

open Matrix
namespace BraidParkedCoefficientAudit
noncomputable section

def maskedStack {m d t : ℕ} (keep : Fin m → Bool)
    (W : Matrix (Fin d) (Fin m) ℂ) (pure : Fin t ↪ Fin m) :
    Matrix (Fin (d+t)) (Fin m) ℂ :=
  Matrix.of fun i j => (finSumFinEquiv.symm i : Fin d ⊕ Fin t).elim
    (fun s => if keep j then W s j else 0) (fun p => if j=pure p then 1 else 0)

/-- Extend a retained kernel basis by all the grouped unit/ordinary
coordinates at once. Those added coordinates may lie INSIDE the retained
mask (parking). The anchor restriction is upper triangular with unit
diagonal; there is no per-slot matrix or rank calculation. -/
theorem maskedStack_surj {m d t : ℕ} (keep : Fin m → Bool)
    (W : Matrix (Fin d) (Fin m) ℂ) (anchor : Fin d ↪ Fin m) (pure : Fin t ↪ Fin m)
    (hkeep : ∀ j, keep (anchor j)=true) (hdisj : ∀ i j, anchor i≠pure j)
    (hUnit : ∀ i j, W i (anchor j)=if i=j then 1 else 0) :
    Function.Surjective (maskedStack keep W pure).mulVec := by
  classical
  let q : Fin d ⊕ Fin t ≃ Fin (d+t) := finSumFinEquiv
  let k : Fin d ⊕ Fin t ↪ Fin m := ⟨Sum.elim anchor pure,by
    intro i j h
    rcases i with i | i <;> rcases j with j | j
    · exact congrArg Sum.inl (anchor.injective h)
    · exact (hdisj i j h).elim
    · exact (hdisj j i h.symm).elim
    · exact congrArg Sum.inr (pure.injective h)⟩
  let e : Fin (d+t) ↪ Fin m := q.symm.toEmbedding.trans k
  let D := (maskedStack keep W pure).submatrix id e
  let X : Matrix (Fin d) (Fin t) ℂ := Matrix.of fun i j =>
    if keep (pure j) then W i (pure j) else 0
  have hE (i : Fin d ⊕ Fin t) : e (q i)=k i := by
    change k (q.symm (q i))=k i
    rw [q.symm_apply_apply]
  have hM : D.submatrix q q = Matrix.fromBlocks 1 X 0 1 := by
    ext i j
    change maskedStack keep W pure (q i) (e (q j))=_
    rw [hE]
    unfold maskedStack
    change (q.symm (q i)).elim (fun s => if keep (k j) then W s (k j) else 0)
      (fun s => if k j=pure s then 1 else 0) = _
    rw [q.symm_apply_apply]
    rcases i with i | i <;> rcases j with j | j
    · change (if keep (anchor j) then W i (anchor j) else 0) =
        (1 : Matrix (Fin d) (Fin d) ℂ) i j
      simp [hkeep,hUnit,Matrix.one_apply]
    · rfl
    · change (if anchor j=pure i then (1 : ℂ) else 0)=0
      rw [if_neg (hdisj j i)]
    · change (if pure j=pure i then (1 : ℂ) else 0)=(1 : Matrix (Fin t) (Fin t) ℂ) i j
      by_cases h : i=j
      · subst j; simp
      · have hh : pure j≠pure i := fun he => h (pure.injective he).symm
        simp [hh,h]
  have hd : D.det=1 := by
    rw [← Matrix.det_submatrix_equiv_self q D,hM,det_fromBlocks_zero₂₁,det_one,det_one,one_mul]
  have hu : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).2 (hd ▸ isUnit_one)
  exact BraidModBridgeAudit.surj_of_square_column_submatrix _ e
    (Matrix.mulVec_surjective_iff_isUnit.2 hu)

#print axioms maskedStack_surj
end
end BraidParkedCoefficientAudit
