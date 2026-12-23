import PaperCycleLeftKernel1338
import Mathlib.LinearAlgebra.Matrix.Rank
namespace RectangularH3.EvenDivisor
open Matrix
open scoped BigOperators

/-- The final linear dimension argument of §6.12, from the exact left-kernel
coordinate detector of the cyclic matrix. One nonzero true left kernel vector
gives the whole image test, not just a necessary row condition. -/
theorem left_image_of_coordinate_detector1338 {I : Type*}
    [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)
    (hdet:A.det=0) (j:I)
    (hdetect : ∀ z : I→ℂ,A.transpose.mulVec z=0→z j=0→z=0) :
    ∃ ζ : I→ℂ,ζ≠0 ∧ A.transpose.mulVec ζ=0 ∧
      ∀ y : I→ℂ,(∃ x,A.mulVec x=y) ↔ dotProduct ζ y=0 := by
  classical
  obtain ⟨ζ,hζ0,hζ⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr
    (show A.transpose.det=0 by rwa [Matrix.det_transpose])
  have hζj : ζ j≠0 := fun h=>hζ0 (hdetect ζ hζ h)
  let K := LinearMap.ker A.transpose.mulVecLin
  let read : K→ₗ[ℂ] ℂ := (LinearMap.proj j).comp K.subtype
  have hread : Function.Injective read := by
    intro x y hh
    change x.val j=y.val j at hh
    have hz : A.transpose.mulVec (x.val-y.val)=0 := (x-y).property
    have h0 : (x.val-y.val) j=0 := sub_eq_zero.mpr hh
    exact Subtype.ext (sub_eq_zero.mp (hdetect _ hz h0))
  have hk : Module.finrank ℂ K≤1 := by
    simpa using LinearMap.finrank_le_finrank_of_injective hread
  let L : (I→ℂ)→ₗ[ℂ] ℂ := dotProductBilin ℂ ℂ ζ
  have hLs : Function.Surjective L := by
    intro c
    refine ⟨Pi.single j (c/ζ j),?_⟩
    change dotProduct ζ (Pi.single j (c/ζ j))=c
    rw [dotProduct_single]
    field_simp [hζj]
  have hle : LinearMap.range A.mulVecLin≤LinearMap.ker L := by
    rintro y ⟨x,rfl⟩
    change dotProduct ζ (A.mulVec x)=0
    rw [←Matrix.dotProduct_transpose_mulVec A x ζ,hζ]
    simp
  have hA := LinearMap.finrank_range_add_finrank_ker A.transpose.mulVecLin
  change A.transpose.rank+Module.finrank ℂ K=Module.finrank ℂ (I→ℂ) at hA
  rw [Matrix.rank_transpose] at hA
  have hL := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.mpr hLs] at hL
  simp only [finrank_top,Module.finrank_self] at hL
  have hEq : LinearMap.range A.mulVecLin=LinearMap.ker L := by
    apply Submodule.eq_of_le_of_finrank_le hle
    change Module.finrank ℂ (LinearMap.ker L)≤A.rank
    omega
  refine ⟨ζ,hζ0,hζ,?_⟩
  intro y
  change y∈LinearMap.range A.mulVecLin ↔ y∈LinearMap.ker L
  rw [hEq]

#print axioms left_image_of_coordinate_detector1338
end RectangularH3.EvenDivisor
