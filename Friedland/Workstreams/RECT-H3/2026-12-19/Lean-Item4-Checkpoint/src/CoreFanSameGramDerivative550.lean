import CoreFanFrozenStackLinearity544
import CoreFanMotionReadout293

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Polynomial RectangularH3.Projective.MotionLift
noncomputable section
variable {a b c r : ℕ}

def frozenStackLinear550 (P : Fin r → Matrix (Fin a × Fin b) (PairArm300 a b) ℂ) :
    (Matrix (Fin a × Fin b) (Fin c) ℂ × Matrix (Fin a × Fin b) (Fin r) ℂ) →ₗ[ℂ]
      Matrix (Fin r × Row302 a b c) (Frame302 a b c r) ℂ where
  toFun z := frozenWordStack542 P z.1 z.2
  map_add' x y := by
    simpa only [Prod.fst_add,Prod.snd_add,one_smul] using
      frozen_word_stack_linear544 P x.1 y.1 x.2 y.2 (1:ℂ)
  map_smul' d x := by
    have h := frozen_word_stack_linear544 P (0 : Matrix (Fin a × Fin b) (Fin c) ℂ) 0
      (0 : Matrix (Fin a × Fin b) (Fin r) ℂ) 0 (1:ℂ)
    simp only [one_smul,add_zero] at h
    have hz : frozenWordStack542 P (0 : Matrix (Fin a × Fin b) (Fin c) ℂ)
        (0 : Matrix (Fin a × Fin b) (Fin r) ℂ)=0 :=
      (add_left_cancel ((add_zero _).trans h)).symm
    change frozenWordStack542 P (d • x.1) (d • x.2)=d • frozenWordStack542 P x.1 x.2
    simpa only [add_zero,hz,one_smul] using
      frozen_word_stack_linear544 P x.1 0 x.2 0 d

def pairWordMatrixLinear550 {I V : Type*} {D : I → Type*} [∀ i, Fintype (D i)]
    (B : (i : I) → D i → V → ℂ) :
    Matrix ((i : I) × D i) Unit ℂ →ₗ[ℂ] Matrix V I ℂ where
  toFun g := pairValues B g
  map_add' u v := by simpa only [one_smul] using gauge_word_add_scale293 B u v (1:ℂ)
  map_smul' d u := by
    have hz : pairValues B (0 : Matrix ((i : I) × D i) Unit ℂ)=0 := by
      apply Matrix.ext
      intro i j
      simp [pairValues]
    change pairValues B (d • u)=d • pairValues B u
    simpa only [add_zero,hz] using gauge_word_add_scale293 B u 0 d

/-- The actual first border coefficient with its common scalar part removed
is linear on the original marked-word directions. -/
def actualBorderDerivative550 {I : Type*} {D : I → Type*} [∀ i, Fintype (D i)]
    (B : (i : I) → D i → Fin a × Fin b → ℂ)
    (basis : Fin c → I) (mark : Fin r → I)
    (S : Matrix (Fin c) (Fin c) ℂ)
    (P : Fin r → Matrix (Fin a × Fin b) (PairArm300 a b) ℂ) :
    Matrix ((i : I) × D i) Unit ℂ →ₗ[ℂ]
      Matrix (Fin r × Row302 a b c) (Frame302 a b c r) ℂ :=
  let W := pairWordMatrixLinear550 B
  let T₁ : Matrix (Fin a × Fin b) I ℂ →ₗ[ℂ] Matrix (Fin a × Fin b) (Fin c) ℂ :=
    { toFun := fun w => w.submatrix _root_.id basis * S⁻¹
      map_add' := by
        intro x y
        change (x.submatrix _root_.id basis + y.submatrix _root_.id basis)*S⁻¹ = _
        exact Matrix.add_mul _ _ _
      map_smul' := by
        intro d x
        change (d • x.submatrix _root_.id basis)*S⁻¹ = d • (x.submatrix _root_.id basis*S⁻¹)
        exact Matrix.smul_mul _ _ _ }
  let T₂ : Matrix (Fin a × Fin b) I ℂ →ₗ[ℂ] Matrix (Fin a × Fin b) (Fin r) ℂ :=
    { toFun := fun w => w.submatrix _root_.id mark
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  (frozenStackLinear550 P).comp ((T₁.prod T₂).comp W)

@[simp] theorem actual_border_derivative_apply550 {I : Type*} {D : I → Type*} [∀ i, Fintype (D i)]
    (B : (i : I) → D i → Fin a × Fin b → ℂ) (basis : Fin c → I) (mark : Fin r → I)
    (S : Matrix (Fin c) (Fin c) ℂ)
    (P : Fin r → Matrix (Fin a × Fin b) (PairArm300 a b) ℂ)
    (g : Matrix ((i : I) × D i) Unit ℂ) :
    actualBorderDerivative550 B basis mark S P g =
      frozenWordStack542 P ((pairValues B g).submatrix _root_.id basis * S⁻¹)
        ((pairValues B g).submatrix _root_.id mark) := rfl

#print axioms actual_border_derivative_apply550
end
end RectangularH3.FortyEight.SmallWide
