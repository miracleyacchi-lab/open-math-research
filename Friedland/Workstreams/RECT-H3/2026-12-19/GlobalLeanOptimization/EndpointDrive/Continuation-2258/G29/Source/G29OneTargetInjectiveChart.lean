import PacketCharts
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace RectangularH3.G29OneTarget
open Matrix MvPolynomial

/-- Independent columns are enforced as a genuine principal open in the
one shared source affine space, including the donor adjustment case. -/
theorem chart_injective_of_witness {I J σ : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J (MvPolynomial σ ℂ)) (p : σ → ℂ)
    (hp : Function.Injective (M.map (eval p)).mulVec) :
    RectangularH3.Packet.Chart (fun q => Function.Injective (M.map (eval q)).mulVec) := by
  classical
  let A := M.map (eval p)
  have ha : Function.Injective (Matrix.toLin' A) := by
    intro u v h
    apply hp
    have he (x : J → ℂ) : Matrix.toLin' A x = (M.map (eval p)).mulVec x :=
      Matrix.toLin'_apply A x
    rwa [he, he] at h
  obtain ⟨f,hf⟩ := (Matrix.toLin' A).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ha)
  let B : Matrix J I ℂ := Matrix.toLin'.symm f
  have hb : B*A = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, show Matrix.toLin' B = f from Matrix.toLin'.apply_symm_apply f]
    exact hf
  let L := B.map (C : ℂ →+* MvPolynomial σ ℂ) * M
  have hd (q : σ → ℂ) : eval q L.det = (B * M.map (eval q)).det := by
    have hB : (B.map (C : ℂ →+* MvPolynomial σ ℂ)).map (eval q) = B := by
      ext i j
      simp [Matrix.map_apply]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, show L = _ from rfl, Matrix.map_mul, hB]
  have h1 : eval p L.det = 1 := by rw [hd, ← show A = M.map (eval p) from rfl, hb, Matrix.det_one]
  have hN : L.det ≠ 0 := by intro h; rw [h,map_zero] at h1; exact zero_ne_one h1
  refine ⟨L.det,hN,fun q hq => ?_⟩
  rw [hd] at hq
  have inj : Function.Injective (B*M.map (eval q)).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hq))
  intro u v he
  apply inj
  simpa only [← Matrix.mulVec_mulVec] using congrArg B.mulVec he

#print axioms chart_injective_of_witness
end RectangularH3.G29OneTarget
