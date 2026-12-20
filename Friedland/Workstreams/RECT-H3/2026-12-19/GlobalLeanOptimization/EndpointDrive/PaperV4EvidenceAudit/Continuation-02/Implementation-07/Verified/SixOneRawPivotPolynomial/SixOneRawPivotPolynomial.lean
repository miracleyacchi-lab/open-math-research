import SixOnePivotChart140
import SixOneCommonSurj140
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

namespace RectangularH3.FirstAxes.SixOne
open MvPolynomial Matrix
open scoped BigOperators Matrix
noncomputable section
variable {G B : Type*} [Fintype B] [DecidableEq B]

/-- The basic owner frames share the same variables for a group even when
the group occurs as a sender, receiver, or both in different tests. -/
def rawOwnerFrame (g : G) : Matrix B B (MvPolynomial (G × B × B) ℂ) :=
  Matrix.of fun i j => X (g,i,j)

theorem rawOwnerFrame_det_ne (g : G) : (rawOwnerFrame (B:=B) g).det ≠ 0 := by
  classical
  let x : G × B × B → ℂ := fun p => if p.2.1=p.2.2 then 1 else 0
  have hI : (rawOwnerFrame g).map (eval x) = (1 : Matrix B B ℂ) := by
    ext i j
    simp [rawOwnerFrame,x,Matrix.one_apply]
  intro h
  have hz := congrArg (eval x) h
  rw [RingHom.map_det,RingHom.mapMatrix_apply,hI,Matrix.det_one,map_zero] at hz
  exact one_ne_zero hz

theorem rawOwner_inv_numerator (p : G × B × B → ℂ) (g : G)
    (h : eval p (rawOwnerFrame g).det ≠ 0) :
    (rawOwnerFrame g).adjugate.map (eval p) =
      eval p (rawOwnerFrame g).det • ((rawOwnerFrame g).map (eval p))⁻¹ := by
  have ha : (rawOwnerFrame g).adjugate.map (eval p) =
      ((rawOwnerFrame g).map (eval p)).adjugate := (eval p).map_adjugate _
  have hd : eval p (rawOwnerFrame g).det =
      ((rawOwnerFrame g).map (eval p)).det := (eval p).map_det _
  rw [ha,Matrix.inv_def,Ring.inverse_eq_inv,← hd,smul_smul,mul_inv_cancel₀ h,one_smul]

def rawFullPivotNumerator {k l : ℕ} {J : Type*}
    (s g₁ g₂ : G) (a : Fin (k+1) → B) (b : Fin (l+1) → B)
    (i : B) (nb : J → B) :
    Matrix (Fin k ⊕ Fin l) J (MvPolynomial (G × B × B) ℂ) :=
  let U : Matrix B B (MvPolynomial (G × B × B) ℂ) := (rawOwnerFrame g₁).adjugate * rawOwnerFrame s
  let V : Matrix B B (MvPolynomial (G × B × B) ℂ) := (rawOwnerFrame g₂).adjugate * rawOwnerFrame s
  Matrix.of fun r j => r.elim
    (fun k => linePivot (fun q => U (a q) i) (fun q => U (a q) (nb j)) k)
    (fun k => linePivot (fun q => V (b q) i) (fun q => V (b q) (nb j)) k)

def actualFullPivotFromFrames {k l : ℕ} {J : Type*}
    (p : G × B × B → ℂ) (s g₁ g₂ : G)
    (a : Fin (k+1) → B) (b : Fin (l+1) → B) (i : B) (nb : J → B) :
    Matrix (Fin k ⊕ Fin l) J ℂ :=
  let U := ((rawOwnerFrame g₁).map (eval p))⁻¹ * (rawOwnerFrame s).map (eval p)
  let V := ((rawOwnerFrame g₂).map (eval p))⁻¹ * (rawOwnerFrame s).map (eval p)
  Matrix.of fun r j => r.elim
    (fun k => linePivot (fun q => U (a q) i) (fun q => U (a q) (nb j)) k)
    (fun k => linePivot (fun q => V (b q) i) (fun q => V (b q) (nb j)) k)

theorem rawFullPivot_readback {k l : ℕ} {J : Type*}
    (p : G × B × B → ℂ) (s g₁ g₂ : G)
    (a : Fin (k+1) → B) (b : Fin (l+1) → B) (i : B) (nb : J → B)
    (h₁ : eval p (rawOwnerFrame g₁).det ≠ 0)
    (h₂ : eval p (rawOwnerFrame g₂).det ≠ 0) :
    (rawFullPivotNumerator s g₁ g₂ a b i nb).map (eval p) =
      Matrix.diagonal (Sum.elim (fun _ : Fin k => (eval p (rawOwnerFrame g₁).det)^2)
        (fun _ : Fin l => (eval p (rawOwnerFrame g₂).det)^2)) *
      actualFullPivotFromFrames p s g₁ g₂ a b i nb := by
  classical
  have hA (g : G) (h : eval p (rawOwnerFrame g).det ≠ 0) :
      ((rawOwnerFrame (B:=B) g).adjugate * rawOwnerFrame s).map (eval p) =
        eval p (rawOwnerFrame g).det •
          (((rawOwnerFrame g).map (eval p))⁻¹ * (rawOwnerFrame s).map (eval p)) := by
    rw [Matrix.map_mul,rawOwner_inv_numerator p g h,Matrix.smul_mul]
  have entry (g : G) (h : eval p (rawOwnerFrame g).det ≠ 0) (r c : B) :
      eval p ((((rawOwnerFrame (B:=B) g).adjugate * rawOwnerFrame s) : Matrix B B (MvPolynomial (G × B × B) ℂ)) r c) =
        eval p (rawOwnerFrame g).det *
          ((((rawOwnerFrame g).map (eval p))⁻¹ * (rawOwnerFrame s).map (eval p)) r c) :=
    congrFun (congrFun (hA g h) r) c
  ext r j
  rcases r with r|r
  · simp only [Matrix.map_apply,rawFullPivotNumerator,Matrix.of_apply,Sum.elim_inl,
      linePivot,map_sub,map_mul,entry g₁ h₁,Matrix.diagonal_mul,actualFullPivotFromFrames]
    ring
  · simp only [Matrix.map_apply,rawFullPivotNumerator,Matrix.of_apply,Sum.elim_inr,
      linePivot,map_sub,map_mul,entry g₂ h₂,Matrix.diagonal_mul,actualFullPivotFromFrames]
    ring

/-- A chosen literal column minor (rather than a separately parametrized
determinant) is nonzero in the owner-frame ring when this same minor
is nonzero at its local specialization. -/
theorem rawFullPivot_minor_ne {k l : ℕ} {J : Type*}
    (p : G × B × B → ℂ) (s g₁ g₂ : G)
    (a : Fin (k+1) → B) (b : Fin (l+1) → B) (i : B) (nb : J → B)
    (cols : Fin k ⊕ Fin l → J)
    (h₁ : eval p (rawOwnerFrame g₁).det ≠ 0)
    (h₂ : eval p (rawOwnerFrame g₂).det ≠ 0)
    (h : ((actualFullPivotFromFrames p s g₁ g₂ a b i nb).submatrix id cols).det ≠ 0) :
    ((rawFullPivotNumerator s g₁ g₂ a b i nb).submatrix id cols).det ≠ 0 := by
  classical
  let d := Sum.elim (fun _ : Fin k => (eval p (rawOwnerFrame g₁).det)^2)
    (fun _ : Fin l => (eval p (rawOwnerFrame g₂).det)^2)
  have hd (r : Fin k ⊕ Fin l) : d r ≠ 0 := by
    cases r
    · exact pow_ne_zero _ h₁
    · exact pow_ne_zero _ h₂
  intro hz
  have hz' := congrArg (eval p) hz
  rw [RingHom.map_det,RingHom.mapMatrix_apply,← Matrix.submatrix_map,
    rawFullPivot_readback p s g₁ g₂ a b i nb h₁ h₂,map_zero] at hz'
  change ((Matrix.diagonal d * actualFullPivotFromFrames p s g₁ g₂ a b i nb).submatrix id cols).det=0 at hz'
  have hm :
      (Matrix.diagonal d * actualFullPivotFromFrames p s g₁ g₂ a b i nb).submatrix id cols =
        Matrix.diagonal d * (actualFullPivotFromFrames p s g₁ g₂ a b i nb).submatrix id cols := by
    ext r c
    simp [Matrix.diagonal_mul]
  rw [hm,Matrix.det_mul,Matrix.det_diagonal] at hz'
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun r _ => hd r) h hz'

end
end RectangularH3.FirstAxes.SixOne
