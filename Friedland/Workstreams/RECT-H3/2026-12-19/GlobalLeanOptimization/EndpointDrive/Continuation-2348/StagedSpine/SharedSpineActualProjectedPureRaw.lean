import SharedSpineLiteralTangent
import SharedSpineContactActualContain

open scoped TensorProduct
namespace RectangularH3.SharedSpine.Literal

/-- A projected pure lift on every literal third coordinate is an original
three-arm pure lift, using precisely the same marks and the same physical
first/second velocities. The correction uses no radial beyond this roster. -/
theorem original_pure_lift_of_coordinate_quotient
    {a b c r : ℕ}
    (x u : Fin r → Fin a → ℂ) (y v : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (e : Fin c → ℂ) (V : Pair a b)
    (h : ∀ k, (radialSpan x y).mkQ
        (∑ s : Fin r, z s k • pairD (x s) (u s) (y s) (v s)) =
      e k • (radialSpan x y).mkQ V) :
    ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
      sumD x u y v z w i j k = V i j * e k := by
  classical
  let W (k : Fin c) : Pair a b :=
    e k • V - ∑ s : Fin r, z s k • pairD (x s) (u s) (y s) (v s)
  have hW (k : Fin c) : W k ∈ radialSpan x y := by
    apply (Submodule.Quotient.mk_eq_zero (p := radialSpan x y)).mp
    change (radialSpan x y).mkQ (e k • V -
      ∑ s : Fin r, z s k • pairD (x s) (u s) (y s) (v s)) = 0
    rw [map_sub,map_smul,h,sub_self]
  have hR (k : Fin c) : ∃ d : Fin r → ℂ,
      (∑ s, d s • radial (x s) (y s)) = W k :=
    (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hW k)
  choose d hd using hR
  refine ⟨fun s k => d k s, ?_⟩
  intro i j k
  have ho := congrArg (fun t : Pair a b => t i j) (hd k)
  simp only [W, Finset.sum_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at ho
  unfold sumD
  rw [Finset.sum_add_distrib]
  simp_rw [mul_comm _ (z _ k), mul_comm _ (d k _)]
  rw [ho]
  ring

/-- Third coordinate slicing turns the native projected tangent equality
directly into the same-label raw three-arm pure lift. -/
theorem original_pure_lift_of_projected_tensor
    {a b c r : ℕ}
    (x u : Fin r → Fin a → ℂ) (y v : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (e : Fin c → ℂ) (V : Pair a b)
    (h : (∑ s : Fin r, z s ⊗ₜ[ℂ] (radialSpan x y).mkQ
        (pairD (x s) (u s) (y s) (v s))) = e ⊗ₜ[ℂ] (radialSpan x y).mkQ V) :
    ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
      sumD x u y v z w i j k = V i j * e k := by
  apply original_pure_lift_of_coordinate_quotient x u y v z e V
  intro k
  let f := TensorProduct.lift ((LinearMap.lsmul ℂ (Pair a b ⧸ radialSpan x y)).comp
    (LinearMap.proj k : (Fin c → ℂ) →ₗ[ℂ] ℂ))
  simpa only [f, map_sum, TensorProduct.lift.tmul, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.lsmul_apply, map_sum, map_smul] using congrArg f h

#print axioms original_pure_lift_of_projected_tensor
#print axioms original_pure_lift_of_coordinate_quotient
end RectangularH3.SharedSpine.Literal
