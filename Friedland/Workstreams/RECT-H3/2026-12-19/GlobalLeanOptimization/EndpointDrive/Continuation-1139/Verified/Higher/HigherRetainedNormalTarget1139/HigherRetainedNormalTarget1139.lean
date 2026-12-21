import HigherRetainedPrescribedPlanes1139
import Mathlib.LinearAlgebra.Matrix.Rank

namespace RectangularH3.LowDeficit
open Module LinearMap Matrix

/-- The actual row matrix for a marked label: its rows access literal
cells of one common retained array, including exactly the shared cells. -/
def higherRetainedRows {H I J : Type*} {E : ℕ}
    (R : HigherRetainedRecordCells H I J → Fin E → ℂ) (i : H) :
    Matrix ((J ⊕ I) ⊕ HigherIncidentCross H i) (Fin E) ℂ :=
  fun q j => R (higherRetainedIncidentCell i q) j

/-- Arbitrary full normal frames can first be realized on one target
retained array, without choosing separate copies of crossed cells. This
is the reference point for a polynomial minor/pivot pullback to the
genuine radial records, not an assertion that the target array is
already such a radial record. -/
theorem higher_retained_prescribed_normal_target1139
    {H I J : Type*} [Fintype H] [Fintype I] [Fintype J] {E f L : ℕ}
    (A : H → Matrix (Fin E) (Fin f) ℂ)
    (hA : ∀ i, Function.Injective (A i).mulVec)
    (hEF : L+f=E) (hRoom : 2*Fintype.card H+E < L+L)
    (hL : Fintype.card J + Fintype.card I + 2*(Fintype.card H-1) = L) :
    ∃ R : HigherRetainedRecordCells H I J → Fin E → ℂ, ∀ i,
      LinearMap.range (A i).mulVecLin = LinearMap.ker (higherRetainedRows R i).mulVecLin ∧
      LinearIndependent ℂ (higherRetainedRows R i).row := by
  classical
  let _ (i : H) : Fintype (HigherIncidentCross H i) := Fintype.ofFinite _
  let T (i : H) : Submodule ℂ (Fin E → ℂ) := LinearMap.ker (A i)ᵀ.mulVecLin
  have hRankA (i : H) : finrank ℂ (LinearMap.range (A i).mulVecLin) = f := by
    rw [LinearMap.finrank_range_of_inj (hA i),Module.finrank_pi,Fintype.card_fin]
  have hT (i : H) : finrank ℂ (T i) = L := by
    have hr : finrank ℂ (LinearMap.range (A i)ᵀ.mulVecLin) = f := by
      change (A i)ᵀ.rank = f
      rw [Matrix.rank_transpose]
      exact hRankA i
    have hk := (A i)ᵀ.mulVecLin.finrank_range_add_finrank_ker
    rw [hr,Module.finrank_pi,Fintype.card_fin] at hk
    change finrank ℂ (T i) = L
    change f + finrank ℂ (T i) = E at hk
    omega
  have hShared (i j : H) (_ : i ≠ j) :
      2*Fintype.card H < finrank ℂ ↥(T i ⊓ T j) := by
    have hh := Submodule.finrank_sup_add_finrank_inf_eq (T i) (T j)
    rw [hT i,hT j] at hh
    have hb := Submodule.finrank_le (T i ⊔ T j)
    rw [Module.finrank_pi,Fintype.card_fin] at hb
    omega
  obtain ⟨R,hR⟩ := higher_retained_record_prescribed_planes1139 T L hShared hT hL
  refine ⟨R,fun i => ?_⟩
  let B := higherRetainedRows R i
  have hSpan : Submodule.span ℂ (Set.range B.row) = T i := (hR i).1
  have hZero : B * A i = 0 := by
    ext j k
    have hRow : B.row j ∈ T i := hSpan ▸ Submodule.subset_span (Set.mem_range_self j)
    have hz := congrFun (LinearMap.mem_ker.mp hRow) k
    change (∑ t, A i t k * B j t) = 0 at hz
    change (∑ t, B j t * A i t k) = 0
    simpa only [mul_comm] using hz
  have hle : LinearMap.range (A i).mulVecLin ≤ LinearMap.ker B.mulVecLin := by
    rintro y ⟨x,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, hZero]
    exact Matrix.zero_mulVec x
  have hRankB : finrank ℂ (LinearMap.range B.mulVecLin) = L := by
    change B.rank = L
    rw [Matrix.rank_eq_finrank_span_row,hSpan,hT]
  have hKerB : finrank ℂ (LinearMap.ker B.mulVecLin) = f := by
    have hk := B.mulVecLin.finrank_range_add_finrank_ker
    rw [hRankB,Module.finrank_pi,Fintype.card_fin] at hk
    omega
  refine ⟨Submodule.eq_of_le_of_finrank_le hle (by rw [hKerB,hRankA]), ?_⟩
  exact (hR i).2

#print axioms higher_retained_prescribed_normal_target1139
end RectangularH3.LowDeficit
