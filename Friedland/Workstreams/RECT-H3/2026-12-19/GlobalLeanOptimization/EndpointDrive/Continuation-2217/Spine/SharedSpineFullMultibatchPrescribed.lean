import SharedSpineFullMultibatchGlues
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Tactic.Abel
namespace RectangularH3.SharedSpine
open Module LinearMap
variable {K G Y D A : Type} [Field K] [Fintype G] [DecidableEq G]
  [AddCommGroup Y] [Module K Y] [AddCommGroup D] [Module K D] [AddCommGroup A] [Module K A]

/-- Literal dual readback of the other batch's pencil through the one common
glued quotient. This uses the same solved graph maps as the radical products. -/
theorem fullMultibatch_other_glued_pencil
    (Z : G → A →ₗ[K] Y) (J : G → A →ₗ[K] D) (g : G)
    (Ag : Y →ₗ[K] Y) (Pg : Y →ₗ[K] A) (lam : K) (r : Dual K Y) (θ : Dual K D) :
    (∀ y, (r.coprod θ) (fullMultibatchGlue (fun h => (Z h).prod (J h))
                          ((Ag y - lam • y,0),Pi.single g (Pg y))) = 0) ↔
    (∀ y, (r.coprod (-(r.comp (Z g)) - θ.comp (J g)))
                          (Ag y - lam • y,Pg y) = 0) := by
  have he (y : Y) :
      (r.coprod θ) (fullMultibatchGlue (fun h => (Z h).prod (J h))
                          ((Ag y - lam • y,0),Pi.single g (Pg y))) =
      (r.coprod (-(r.comp (Z g)) - θ.comp (J g)))
                          (Ag y - lam • y,Pg y) := by
    rw [fullMultibatchGlue_other]
    simp
    abel
  simp_rw [he]

omit [DecidableEq G] in
/-- The first batch needs no readjustment, as the same quotient is the identity
on its corner. -/
theorem fullMultibatch_first_glued_pencil
    (Z : G → A →ₗ[K] Y) (J : G → A →ₗ[K] D)
    (A₁ : Y →ₗ[K] Y) (P₁ : Y →ₗ[K] D) (lam : K) (r : Dual K Y) (θ : Dual K D) :
    (∀ y, (r.coprod θ) (fullMultibatchGlue (fun h => (Z h).prod (J h))
                          ((A₁ y - lam • y,P₁ y),0)) = 0) ↔
    (∀ y, (r.coprod θ) (A₁ y - lam • y,P₁ y) = 0) := by
  simp_rw [fullMultibatchGlue_first]

/-- Prescribing all graph correction evaluations on one stack realizes every
distinguished projected pencil lift, via the original shared quotient. -/
theorem fullMultibatch_other_glued_prescribed
    {L : Type} (Z : G → A →ₗ[K] Y) (J : G → A →ₗ[K] D) (g : G)
    (Ag : Y →ₗ[K] Y) (Pg : Y →ₗ[K] A) (lam : L → K)
    (r : L → Dual K Y) (old : L → Dual K A) (target : L → Dual K D)
    (hZ : (LinearMap.pi r).comp (Z g) =
      LinearMap.pi (fun i => -(old i) - (target i).comp (J g))) (i : L) :
    (∀ y, ((r i).coprod (target i)) (fullMultibatchGlue (fun h => (Z h).prod (J h))
                          ((Ag y - lam i • y,0),Pi.single g (Pg y))) = 0) ↔
    (∀ y, ((r i).coprod (old i)) (Ag y - lam i • y,Pg y) = 0) := by
  rw [fullMultibatch_other_glued_pencil]
  have he : (r i).comp (Z g) = -(old i) - (target i).comp (J g) := by
    ext v
    exact congrFun (LinearMap.congr_fun hZ v) i
  have hm : -((r i).comp (Z g)) - (target i).comp (J g) = old i := by
    rw [he]
    abel
  rw [hm]

#print axioms fullMultibatch_other_glued_pencil
#print axioms fullMultibatch_other_glued_prescribed
#print axioms fullMultibatch_first_glued_pencil
end RectangularH3.SharedSpine
