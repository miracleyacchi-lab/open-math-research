import ThirdG9ActualIncidence1248

namespace RectangularH3.ThirdG9
variable {K X Y I B : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y]

/-- Projective rescaling does not alter a single literal donor predicate
on the same physical labels. -/
theorem actual_block_incidence_smul_iff (part : I → B) (b : B)
    (E : {i // part i = b} → {i // part i = b} → Prop)
    (F : X →ₗ[K] Y →ₗ[K] K) (a : K) (ha : a ≠ 0)
    (q : {i // part i = b} → X × Y) :
    actualBlockIncidence part b E (a • F) q ↔ actualBlockIncidence part b E F q := by
  simp [actualBlockIncidence, LinearMap.smul_apply, smul_eq_mul, ha]

#print axioms actual_block_incidence_smul_iff
end RectangularH3.ThirdG9
