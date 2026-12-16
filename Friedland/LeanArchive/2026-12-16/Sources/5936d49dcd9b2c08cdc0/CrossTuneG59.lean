import ActualCrossG59
import PairBlockG59
namespace RectangularH3.G59
noncomputable section
open MvPolynomial
open scoped BigOperators
variable {a b c : ℕ}
def updateTilt (p : TiltPar a b c → ℂ) (q : Fin a) (w : Vec b) (t : ℂ) :
    TiltPar a b c → ℂ :=
  fun (j,l) => l.elim (fun s => Function.update (tiltU p) q (tiltU p q + t • w) j s)
    (fun s => p (j,.inr s))

theorem update_quot_dd {I : Type*} [Fintype I] (y : I → Vec b) (hy : LinearIndependent ℂ y)
    (p : TiltPar a b c → ℂ) (q i j k : Fin a) (w : Vec b) (t : ℂ) (hw : w ∈ oldSpace y) :
    qmap y hy (dd (tiltU (updateTilt p q w t)) i j k) = qmap y hy (dd (tiltU p) i j k) := by
  have hh : qmap y hy w = 0 := (qmap_zero_iff y hy w).2 hw
  have he (s : Fin a) : qmap y hy (tiltU (updateTilt p q w t) s) = qmap y hy (tiltU p s) := by
    change qmap y hy (Function.update (tiltU p) q (tiltU p q+t • w) s) = _
    by_cases hs : s=q
    · subst s
      rw [Function.update_self,map_add,map_smul,hh,smul_zero,add_zero]
    · rw [Function.update_of_ne hs]
  simp only [dd,map_smul,map_sub,he]

theorem update_hardMatrix {I J : Type*} [Fintype I] [Fintype J]
    (y : I → Vec b) (z : J → Vec c) (hy : LinearIndependent ℂ y) (hz : LinearIndependent ℂ z)
    (p : TiltPar a b c → ℂ) (q i k : Fin a) (w : Vec b) (t : ℂ) (hw : w ∈ oldSpace y) :
    (hardMatrix y z hy hz i k).map (eval (updateTilt p q w t)) =
      (hardMatrix y z hy hz i k).map (eval p) := by
  ext s j
  simp only [Matrix.map_apply,hardMatrix_eval,update_quot_dd y hy _ _ _ _ _ _ _ hw]
  rfl

theorem update_dd {i k : Fin a} (p : TiltPar a b c → ℂ) (q j : Diff i k)
    (w : Vec b) (t : ℂ) :
    dd (tiltU (updateTilt p q.val w t)) i j.val k =
      dd (tiltU p) i j.val k + if j = q then ((slope q.val-slope i)⁻¹ * t) • w else 0 := by
  change dd (Function.update (tiltU p) q.val (tiltU p q.val+t • w)) i j.val k = _
  unfold dd
  rw [Function.update_of_ne (Ne.symm q.property.1), Function.update_of_ne (Ne.symm q.property.2)]
  by_cases h : j=q
  · subst j
    rw [Function.update_self,if_pos rfl,show tiltU p q.val + t • w - tiltU p i =
      (tiltU p q.val - tiltU p i) + t • w by abel,smul_add,mul_smul]
    abel
  · rw [Function.update_of_ne (fun hh => h (Subtype.ext hh)),if_neg h,add_zero]

theorem crossed_mul_update {E : Type*} [Fintype E] {i k : Fin a}
    (Hy : Vec b →ₗ[ℂ] ℂ) (Hz : Vec c →ₗ[ℂ] ℂ) (α β : ℂ) (Y Z : E → ℂ)
    (p : TiltPar a b c → ℂ) (q : Diff i k) (u : Diff i k → ℂ) (w : Vec b) (t : ℂ) :
    ((crossed i k Hy Hz α β Y Z).map (eval (updateTilt p q.val w t))).mulVec u =
      ((crossed i k Hy Hz α β Y Z).map (eval p)).mulVec u +
      (t * (α * Hy w * (slope q.val-slope i)⁻¹ * u q)) • Y := by
  classical
  ext l
  let C := crossed i k Hy Hz α β Y Z
  change (∑ j, eval (updateTilt p q.val w t) (C l j) * u j) =
    (∑ j, eval p (C l j) * u j) + t * (α * Hy w * (slope q.val-slope i)⁻¹ * u q) * Y l
  have hh (j : Diff i k) :
      eval (updateTilt p q.val w t) (C l j) * u j =
      eval p (C l j) * u j +
        if j=q then t * (α * Hy w * (slope q.val-slope i)⁻¹ * u q) * Y l else 0 := by
    simp only [C,crossed_eval,update_dd]
    have he : tiltV (updateTilt p q.val w t) = tiltV p := rfl
    rw [he]
    by_cases h : j=q
    · subst j
      simp only [↓reduceIte,map_add,map_smul,smul_eq_mul]
      ring
    · simp [h]
  simp_rw [hh]
  rw [Finset.sum_add_distrib,Fintype.sum_ite_eq']
#print axioms update_hardMatrix
#print axioms crossed_mul_update
end
end RectangularH3.G59
