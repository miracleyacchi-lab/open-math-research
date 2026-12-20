import SharedSpineFirstAffineShear
import SharedSpineFirstBatchActualP
import Mathlib.LinearAlgebra.Dual.Basis

namespace RectangularH3.SharedSpine
open Module Matrix LinearMap MvPolynomial
variable {K B D : Type} [Field K] [Infinite K] [DecidableEq B] [Fintype D] [DecidableEq D]
variable {b₀ k f d : ℕ}

/-- Physical dual readback of the actual first affine specialization. The
same shear E,C determines the first row and the P passed to other batches. -/
theorem firstAffine_physical_shear_Q_safe (batch : Fin k → B) (first : B)
    (sel : FirstAffineRows batch first d ↪ Fin b₀)
    (r : FirstAffineRows batch first d → Dual K (Fin b₀ → K))
    (θ : FirstAffineRows batch first d → Dual K (D → K))
    (hr : LinearIndependent K r)
    (F₁ : (Fin b₀ → K) →ₗ[K] (Fin b₀ → K) × (D → K))
    (hP₀ : Function.Surjective ((LinearMap.snd K _ _).comp F₁))
    (Q : MvPolynomial (NormalFrameAffineVars b₀ k f d D) K) (hQ : Q ≠ 0) :
    ∃ (E : Dual K (Fin b₀ → K) ≃ₗ[K] Dual K (Fin b₀ → K))
      (C : Dual K (Fin b₀ → K) →ₗ[K] Dual K (D → K))
      (x : NormalFrameAffineVars b₀ k f d D → K),
      eval x Q ≠ 0 ∧
      Function.Surjective ((LinearMap.snd K _ _).comp (firstBatchChangedRow E C F₁)) ∧
        ∀ t, x (firstAffineFrameVar batch first t) =
          t.2.elim (fun j => E (r t.1) (Pi.single j 1))
            (fun j => (θ t.1 + C (r t.1)) (Pi.single j 1)) := by
  classical
  let eY := (Pi.basisFun K (Fin b₀)).dualBasis.equivFun
  let eD := (Pi.basisFun K D).dualBasis.equivFun
  have hl : LinearIndependent K (fun i => eY (r i)) :=
    hr.map' eY.toLinearMap eY.ker
  obtain ⟨E,C,x,hx,he⟩ := firstAffine_shear_Q_safe batch first sel (fun i => eY (r i)) (fun i => eD (θ i)) hl Q hQ

  let ED := (eY.trans E).trans eY.symm
  let CD := eD.symm.toLinearMap.comp (C.comp eY.toLinearMap)
  refine ⟨ED,CD,x,hx,firstBatch_changed_P_onto ED CD F₁ hP₀,?_⟩
  have sy (v : Dual K (Fin b₀ → K)) (j : Fin b₀) : eY v j = v (Pi.single j 1) := by
    simp [eY, Basis.dualBasis_equivFun]
  have sd (v : Dual K (D → K)) (j : D) : eD v j = v (Pi.single j 1) := by
    simp [eD, Basis.dualBasis_equivFun]
  intro ⟨i,j⟩
  rw [he]
  rcases j with j | j
  · change E (eY (r i)) j = ED (r i) (Pi.single j 1)
    rw [← sy]
    simp [ED]
  · change (eD (θ i) + C (eY (r i))) j = (θ i + CD (r i)) (Pi.single j 1)
    rw [← sd]
    simp [CD]
    
#print axioms firstAffine_physical_shear_Q_safe
end RectangularH3.SharedSpine
