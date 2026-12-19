import CoreFanLiteralGaugeKernel465

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap
noncomputable section

/-- A sliced actual pair relation modulo the original global radial span
extends to an actual literal left relation without moving the marks. -/
theorem literal_radial_restore471 {a b c r : ℕ} (m : Mark293 a b c r)
    (η : Fin r → PairArm300 a b → ℂ)
    (h : ∀ k : Fin c, (∑ i, m.z i k • (literalPairMatrix362 m i *ᵥ η i)) ∈
      rawRadialSpan313 (literalMarkPack294 m)) :
    ∃ u ∈ ker (literalJac293 m).transpose.mulVecLin, ∀ i, literalPairVelocity465 u i=η i := by
  classical
  choose C hC using fun k => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (h k)
  let u : Arm293 a b c r → ℂ := fun p =>
    match p.2 with
    | .inl j => η p.1 (.inl j)
    | .inr (.inl j) => η p.1 (.inr j)
    | .inr (.inr k) => -C k p.1
  refine ⟨u,mem_ker.mpr ?_,?_⟩
  · funext p
    change ((literalJac293 m).transpose *ᵥ u) p=0
    rw [literalJac_apply293]
    have hk := congrFun (hC p.2) p.1
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hk
    have hEq (i) : u (i,.inl p.1.1) * (m.y i p.1.2 * m.z i p.2) +
          m.x i p.1.1 * (u (i,.inr (.inl p.1.2)) * m.z i p.2) +
          m.x i p.1.1 * (m.y i p.1.2 * u (i,.inr (.inr p.2))) =
        m.z i p.2 * (literalPairMatrix362 m i *ᵥ η i) p.1 -
          C p.2 i * literalRadial302 (literalMarkPack294 m) i p.1 := by
      rw [literal_pair_read362,literalRadial302,literalMarkOf_pack294]
      change η i (.inl p.1.1) * _ + _ * (η i (.inr p.1.2) * _) +
        _ * (_ * (-C p.2 i)) = _
      ring
    simp_rw [hEq]
    rw [Finset.sum_sub_distrib,hk,sub_self]
  · intro i
    funext p
    cases p <;> rfl

#print axioms literal_radial_restore471
end
end RectangularH3.FortyEight.SmallWide
