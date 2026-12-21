import ThirdG9G2FourVariation1139

namespace RectangularH3.ThirdG9
variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y]

/-- The shared label is moved once, with one pair of physical directions.
The two owner equations divide by the same formal parameter. At t=0 the
displayed quotients are the paper's additional normalized radial rows. -/
theorem g2_source_bridge_radials (P Q : X →ₗ[K] Y →ₗ[K] K)
    (xα v : X) (yβ w : Y) (t : K) (hP : P xα = 0) (hQ : Q.flip yβ = 0) :
    P (xα+t•v) (yβ+t•w) = t * P v (yβ+t•w) ∧
    Q (xα+t•v) (yβ+t•w) = t * Q (xα+t•v) w := by
  have hq (x : X) : Q x yβ = 0 := congrArg (fun f : X →ₗ[K] K => f x) hQ
  constructor
  · simp [map_add, map_smul, hP, LinearMap.smul_apply, smul_eq_mul, mul_add]
  · simp [map_add, map_smul, hq, smul_eq_mul]

/-- The limiting pair of cross rows on the *sum* of the two source forms.
The labels xk,yk are retained, and each nonzero term is at its original
orientation, rather than an independently resampled copy. -/
theorem g2_source_bridge_cross_limit (P Q : X →ₗ[K] Y →ₗ[K] K)
    (xα xk : X) (yβ yk : Y) (hP : P xα = 0) (hQ : Q.flip yβ = 0) :
    (P+Q) xα yk = Q xα yk ∧ (P+Q) xk yβ = P xk yβ := by
  have hq : Q xk yβ = 0 := congrArg (fun f : X →ₗ[K] K => f xk) hQ
  simp [hP, hq]

#print axioms g2_source_bridge_radials
#print axioms g2_source_bridge_cross_limit
end RectangularH3.ThirdG9
