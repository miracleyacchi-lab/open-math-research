import NearRepRawSource153
import Mathlib.Data.ZMod.Basic

namespace RectangularH3.SmallWide.SplitReverse153
open Matrix Submodule RectangularH3.SmallWide.RepChart153
open scoped Matrix
noncomputable section

/-- A checked modular determinant for an integer chart serves over
characteristic zero, without lifting arbitrary modular kernel vectors. -/
theorem nonzero_det_of_mod {p : ℕ} {K : Type*} [Fintype K] [DecidableEq K]
    (A : Matrix K K ℤ) (h : (A.map (Int.castRingHom (ZMod p))).det ≠ 0) :
    A.det ≠ 0 := by
  intro h0
  apply h
  rw [← RingHom.mapMatrix_apply,← RingHom.map_det,h0,map_zero]

theorem det_nonzero_cast_of_mod {p : ℕ} {F K : Type*} [Field F] [CharZero F]
    [Fintype K] [DecidableEq K]
    (A : Matrix K K ℤ) (h : (A.map (Int.castRingHom (ZMod p))).det ≠ 0) :
    (A.map (Int.castRingHom F)).det ≠ 0 := by
  rw [← RingHom.mapMatrix_apply,← RingHom.map_det]
  exact Int.cast_ne_zero.mpr (nonzero_det_of_mod A h)

theorem raw_frame_cast_of_mod {p : ℕ} {F K D N : Type*} [Field F] [CharZero F]
    [Fintype K] [Fintype D] [Fintype N] [DecidableEq K] [DecidableEq D]
    (A : Matrix K N ℤ) (e : N ≃ K ⊕ D)
    (h : (pivotLeft (A.map (Int.castRingHom (ZMod p))) e).det ≠ 0) :
    let W := (rawKernelFrame A e).map (Int.castRingHom F)
    Function.Injective W.mulVec ∧
      LinearMap.range W.mulVecLin = LinearMap.ker (A.map (Int.castRingHom F)).mulVecLin := by
  rw [rawKernelFrame_map]
  have h' : ((pivotLeft A e).map (Int.castRingHom (ZMod p))).det ≠ 0 := h
  exact rawKernelFrame_exact _ _ (det_nonzero_cast_of_mod (F:=F) (pivotLeft A e) h')

/-- The second chart uses the earlier-tail restrictions of the actual
first kernel basis, over the integers.  Modular certificates for both
pivots produce the exact nested kernel and its actual core coefficients. -/
theorem nested_tail_chart_of_mod {p : ℕ} {F K D N E S C : Type*} [Field F] [CharZero F]
    [Fintype K] [Fintype D] [Fintype N] [Fintype E] [Fintype S]
    [DecidableEq K] [DecidableEq D] [DecidableEq E] [DecidableEq S]
    (A : Matrix K N ℤ) (e : N ≃ K ⊕ D) (f : D ≃ E ⊕ S)
    (earlier : E → N) (core : C → N)
    (h : (pivotLeft (A.map (Int.castRingHom (ZMod p))) e).det ≠ 0)
    (ht : (pivotLeft
      (((rawKernelFrame A e).submatrix earlier id).map (Int.castRingHom (ZMod p))) f).det ≠ 0) :
    let W := rawKernelFrame A e
    let T := rawKernelFrame (W.submatrix earlier id) f
    let Wc := W.map (Int.castRingHom F)
    let Tc := T.map (Int.castRingHom F)
    Function.Injective Wc.mulVec ∧
      LinearMap.range Wc.mulVecLin = LinearMap.ker (A.map (Int.castRingHom F)).mulVecLin ∧
      Function.Injective Tc.mulVec ∧
      LinearMap.range Tc.mulVecLin = LinearMap.ker (Wc.submatrix earlier id).mulVecLin ∧
      ((W.submatrix core id)*T).map (Int.castRingHom F) = (Wc.submatrix core id)*Tc := by
  obtain ⟨hw,hwk⟩ := raw_frame_cast_of_mod (F:=F) A e h
  obtain ⟨ht',htk⟩ := raw_frame_cast_of_mod (F:=F) ((rawKernelFrame A e).submatrix earlier id) f ht
  exact ⟨hw,hwk,ht',htk,Matrix.map_mul⟩

#print axioms raw_frame_cast_of_mod
#print axioms nested_tail_chart_of_mod
end
end RectangularH3.SmallWide.SplitReverse153
