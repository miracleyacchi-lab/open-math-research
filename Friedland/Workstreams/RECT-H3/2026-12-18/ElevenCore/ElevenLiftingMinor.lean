import ElevenFourRowSpan
import Mathlib.LinearAlgebra.Matrix.Polynomial

namespace RectangularH3.ElevenCore

open Polynomial

theorem lifting_pencil_nonzero
    {J : Type*} [Fintype J] [DecidableEq J]
    (A B : Matrix J J ℂ) (ha : A.det ≠ 0) :
    (X • A.map C + B.map C).det ≠ 0 := by
  intro h
  have hc := Polynomial.coeff_det_X_add_C_card A B
  rw [h, Polynomial.coeff_zero] at hc
  exact ha hc.symm

theorem lifting_pencil_eval
    {J : Type*} [Fintype J] [DecidableEq J]
    (A B : Matrix J J ℂ) (z : ℂ) :
    ((X • A.map C + B.map C).det).eval z = (z • A + B).det := by
  change (Polynomial.evalRingHom z) ((X • A.map C + B.map C).det) = _
  rw [← RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply]

theorem lifting_pencil_finite_bad
    {J : Type*} [Fintype J] [DecidableEq J]
    (A B : Matrix J J ℂ) (ha : A.det ≠ 0) :
    ∃ bad : Finset ℂ, ∀ z ∉ bad, (z • A + B).det ≠ 0 := by
  classical
  let p := (X • A.map C + B.map C).det
  have hp : p ≠ 0 := lifting_pencil_nonzero A B ha
  refine ⟨p.roots.toFinset, ?_⟩
  intro z hz hzero
  apply hz
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots hp).mpr
  change ((X • A.map C + B.map C).det).eval z = 0
  rw [lifting_pencil_eval, hzero]

#print axioms lifting_pencil_finite_bad
end RectangularH3.ElevenCore
