import BraidSlotReduction
import BraidNear
import BraidModBridge
open Matrix RectangularH3.Packet
open BraidKernelPartialAudit

namespace BraidNearFrameAudit
noncomputable section

variable {m k d : ℕ}

/-- Kernel derivatives (d rows) and the ordinary evaluation row. -/
def nearFrame (keep : Fin m → Bool) (eval : Fin m) (W : Matrix (Fin d) (Fin m) ℂ) :
    Matrix (Fin (d+1)) (Fin m) ℂ :=
  Matrix.of fun i j => Fin.lastCases (if j=eval then 1 else 0)
    (fun l => if keep j then W l j else 0) i

theorem kernel_frame_on_core (Z : Matrix (Fin m) (Fin k) ℂ) (hSpark : Spark Z)
    (hDim : m=k+d) (core : Fin d ↪ Fin m) :
    ∃ W : Matrix (Fin d) (Fin m) ℂ, W*Z=0 ∧
      ∀ i j, W i (core j)=(if i=j then 1 else 0) := by
  classical
  have hf (i : Fin d) :
      ∃ w : Fin m → ℂ, vecMul w Z=0 ∧ ∀ j, w (core j)=(if i=j then 1 else 0) :=
    kernel_partial_assignment Z hSpark hDim core le_rfl (fun j => if i=j then 1 else 0)
  choose W hW hI using hf
  refine ⟨Matrix.of W,?_,hI⟩
  ext i j
  rw [Matrix.mul_apply_eq_vecMul]
  change vecMul (W i) Z j=0
  rw [hW i]
  rfl

theorem near_frame_identity (keep : Fin m → Bool) (eval : Fin m) (core : Fin d ↪ Fin m)
    (hkeep : ∀ j, keep (core j)=true) (hEval : keep eval=false)
    (W : Matrix (Fin d) (Fin m) ℂ)
    (hUnit : ∀ i j, W i (core j)=(if i=j then 1 else 0)) :
    (nearFrame keep eval W).submatrix id (Fin.lastCases eval core)=1 := by
  ext i j
  refine Fin.lastCases ?_ (fun a => ?_) i
  · refine Fin.lastCases ?_ (fun b => ?_) j
    · simp [nearFrame]
    · have hne : core b≠eval := fun h => by
        have ht := hkeep b
        rw [h,hEval] at ht
        contradiction
      simp [nearFrame,hne,Ne.symm (Fin.castSucc_ne_last b)]
  · refine Fin.lastCases ?_ (fun b => ?_) j
    · simp [nearFrame,hEval]
    · simp [nearFrame,Matrix.one_apply,hkeep,hUnit]

theorem near_frame_surj (keep : Fin m → Bool) (eval : Fin m) (core : Fin d ↪ Fin m)
    (hkeep : ∀ j, keep (core j)=true) (hEval : keep eval=false)
    (W : Matrix (Fin d) (Fin m) ℂ)
    (hUnit : ∀ i j, W i (core j)=(if i=j then 1 else 0)) :
    Function.Surjective (nearFrame keep eval W).mulVec := by
  classical
  let e : Fin (d+1) ↪ Fin m := ⟨Fin.lastCases eval core,by
    have hno (b : Fin d) : core b≠eval := fun h => by
      have ht := hkeep b
      rw [h,hEval] at ht
      contradiction
    intro i j
    refine Fin.lastCases ?_ (fun a => ?_) i
    · refine Fin.lastCases ?_ (fun b => ?_) j
      · exact fun _ => rfl
      · intro h
        exact (hno b (by simpa using h.symm)).elim
    · refine Fin.lastCases ?_ (fun b => ?_) j
      · intro h
        exact (hno a (by simpa using h)).elim
      · intro h
        exact congrArg Fin.castSucc (core.injective (by simpa using h))⟩
  have hS : Function.Surjective
      ((nearFrame keep eval W).submatrix id (Fin.lastCases eval core)).mulVec := by
    rw [near_frame_identity keep eval core hkeep hEval W hUnit]
    exact mulVec_surjective_iff_isUnit.mpr isUnit_one
  exact BraidModBridgeAudit.surj_of_square_column_submatrix (nearFrame keep eval W) e hS

#print axioms kernel_frame_on_core
#print axioms near_frame_surj
end
end BraidNearFrameAudit
