import CoreFanFrozenStackLinearity544
import CoreFanMotionReadout293

namespace RectangularH3.FortyEight.SmallWide
open Matrix Polynomial RectangularH3.Projective.MotionLift
noncomputable section

/-- Exact cleared border jet of the actual fixed-pair word motion. The
Hessian is read from the same moving word as the support, so there is
no separate condition on a chosen lift of third-mark velocities. -/
theorem frozen_border_first545 {a b c r : ℕ} {I : Type*} {D : I → Type*}
    [∀ i, Fintype (D i)]
    (B : (i : I) → D i → Fin a × Fin b → ℂ) (s : Fin r → I)
    (P : Fin r → Matrix (Fin a × Fin b) (PairArm300 a b) ℂ)
    (T : Matrix (Fin a × Fin b) (Fin c) ℂ[X]) (N : Matrix ((i : I) × D i) Unit ℂ[X])
    (T₀ V : Matrix (Fin a × Fin b) (Fin c) ℂ)
    (f g : Matrix ((i : I) × D i) Unit ℂ) (d : ℂ)
    (hT₀ : atParam T 0=T₀) (hN₀ : atParam N 0=f)
    (hT₁ : pCoeff 1 T=d • T₀+V) (hN₁ : pCoeff 1 N=d • f+g) :
    let W := fun v => (pairValues B v).submatrix _root_.id s
    let A := frozenWordStack542 (fun i => (P i).map Polynomial.C) T
      ((gaugeWordNumerator293 B N).submatrix _root_.id s)
    atParam A 0=frozenWordStack542 P T₀ (W f) ∧
      pCoeff 1 A=d • frozenWordStack542 P T₀ (W f)+frozenWordStack542 P V (W g) ∧
      ∀ t, atParam A t=frozenWordStack542 P (atParam T t) (W (atParam N t)) := by
  dsimp only
  let A := frozenWordStack542 (fun i => (P i).map Polynomial.C) T
    ((gaugeWordNumerator293 B N).submatrix _root_.id s)
  have hAt (t : ℂ) : atParam A t = frozenWordStack542 P (atParam T t)
      ((pairValues B (atParam N t)).submatrix _root_.id s) := by
    rw [show A=frozenWordStack542 _ T _ from rfl,frozen_word_stack_param544]
    change frozenWordStack542 P (atParam T t)
      ((atParam (gaugeWordNumerator293 B N) t).submatrix _root_.id s) = _
    rw [gauge_word_at293]
  refine ⟨by rw [hAt,hT₀,hN₀],?_,hAt⟩
  change pCoeff 1 A = _
  rw [show A=frozenWordStack542 _ T _ from rfl,frozen_word_stack_coeff542,hT₁]
  change frozenWordStack542 P (d • T₀+V)
      ((pCoeff 1 (gaugeWordNumerator293 B N)).submatrix _root_.id s) = _
  rw [gauge_word_coeff293,hN₁,gauge_word_add_scale293]
  exact frozen_word_stack_linear544 P T₀ V
    ((pairValues B f).submatrix _root_.id s) ((pairValues B g).submatrix _root_.id s) d

#print axioms frozen_border_first545
end
end RectangularH3.FortyEight.SmallWide
