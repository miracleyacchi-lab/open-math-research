import ThirdG7EffectiveChart1331
import Mathlib.LinearAlgebra.StdBasis

namespace RectangularH3.ThirdG9
open scoped BigOperators
variable {K : Type*} [Field K] {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def g7LinearCoeffs (L : (I → K) →ₗ[K] K) : I → K :=
  fun j => L ((Pi.basisFun K I) j)

theorem g7_diagonal_in_actual_frame (L : (I → K) →ₗ[K] K) (y : I → K) :
    L y = g7Dot (g7LinearCoeffs L) y := by
  conv_lhs => rw [← (Pi.basisFun K I).sum_repr y]
  simp [g7Dot, g7LinearCoeffs, map_sum, map_smul, smul_eq_mul, mul_comm]

theorem g7_actual_nonradical_has_pivot (L : (I → K) →ₗ[K] K) (h : L ≠ 0) :
    ∃ i, g7LinearCoeffs L i ≠ 0 := by
  by_contra! hz
  apply h
  apply LinearMap.ext
  intro y
  change L y = 0
  rw [g7_diagonal_in_actual_frame]
  simp [g7Dot,hz]

noncomputable def g7_actual_diagonal_chart (L : (I → K) →ₗ[K] K) (i : I)
    (hi : g7LinearCoeffs L i ≠ 0) :
    {y // L y = 0} ≃ ({j // j ≠ i} → K) where
  toFun y j := y.val j.val
  invFun z := ⟨g7OnePivot (g7LinearCoeffs L) i z, by
    rw [g7_diagonal_in_actual_frame]
    exact g7_onePivot_dot_zero _ _ hi z⟩
  left_inv y := Subtype.ext (g7_onePivot_readback _ _ _ hi (by
    rw [← g7_diagonal_in_actual_frame]
    exact y.property))
  right_inv z := funext fun j => by simp [g7OnePivot,j.property]

/-- The punctured second vector is also part of the chart. The first
vector is *not* resampled: its actual coefficient supplies the denominator. -/
noncomputable def g7_actual_nonzero_pair_chart {X : Type*} [AddCommGroup X] [Module K X]
    (F : X →ₗ[K] (I → K) →ₗ[K] K) (i : I) :
    {p : X × (I → K) // g7LinearCoeffs (F p.1) i ≠ 0 ∧ F p.1 p.2 = 0 ∧ p.2 ≠ 0} ≃
    {q : X × ({j // j ≠ i} → K) // g7LinearCoeffs (F q.1) i ≠ 0 ∧ q.2 ≠ 0} where
  toFun p := ⟨(p.val.1, fun j => p.val.2 j.val), p.property.1, by
    have he : g7OnePivot (g7LinearCoeffs (F p.val.1)) i (fun j => p.val.2 j.val) = p.val.2 := by
      apply g7_onePivot_readback _ _ _ p.property.1
      rw [← g7_diagonal_in_actual_frame]
      exact p.property.2.1
    exact (g7_onePivot_nonzero_iff _ _ _).mp (he.symm ▸ p.property.2.2)⟩
  invFun q := ⟨(q.val.1, g7OnePivot (g7LinearCoeffs (F q.val.1)) i q.val.2),
    q.property.1, by
      rw [g7_diagonal_in_actual_frame]
      exact g7_onePivot_dot_zero _ _ q.property.1 _,
    (g7_onePivot_nonzero_iff _ _ _).mpr q.property.2⟩
  left_inv p := Subtype.ext (Prod.ext rfl (g7_onePivot_readback _ _ _ p.property.1 (by
    rw [← g7_diagonal_in_actual_frame]
    exact p.property.2.1)))
  right_inv q := Subtype.ext (Prod.ext rfl (funext fun j => by simp [g7OnePivot,j.property]))

theorem g7_effective_nonzero_pair_slots (i : I) :
    Fintype.card (I ⊕ {j // j ≠ i}) = 2 * Fintype.card I - 1 := by
  rw [Fintype.card_sum, g7_offPivot_card]
  omega

theorem g7_nonzero_second_iff_other_slot
    (L : (I → K) →ₗ[K] K) (i : I) (hi : g7LinearCoeffs L i ≠ 0) :
    (∃ y, L y = 0 ∧ y ≠ 0) ↔ ∃ j : I, j ≠ i := by
  classical
  let e := g7_actual_diagonal_chart L i hi
  constructor
  · rintro ⟨y,hy,hy0⟩
    by_contra! h
    have hz : (fun j : {j // j ≠ i} => y j.val) = 0 := by
      funext j
      exact (j.property (h j.val)).elim
    apply hy0
    rw [← g7_onePivot_readback (g7LinearCoeffs L) y i hi (by
      rw [← g7_diagonal_in_actual_frame]
      exact hy), hz]
    by_contra hn
    exact (g7_onePivot_nonzero_iff _ _ _).mp hn rfl
  · rintro ⟨j,hj⟩
    let z : {j // j ≠ i} → K := fun _ => 1
    have hz : z ≠ 0 := by
      intro h
      have hb : (1 : K) = 0 := congrFun h ⟨j,hj⟩
      exact one_ne_zero hb
    exact ⟨(e.symm z).val, (e.symm z).property,
      (g7_onePivot_nonzero_iff _ _ _).mpr hz⟩

#print axioms g7_actual_nonradical_has_pivot
#print axioms g7_actual_diagonal_chart
#print axioms g7_actual_nonzero_pair_chart
#print axioms g7_effective_nonzero_pair_slots
#print axioms g7_nonzero_second_iff_other_slot
end RectangularH3.ThirdG9
