import Mathlib

namespace ResearchVerification.Friedland.ExtraArmKernel

/-- The joint map is injective exactly when its two zero kernels meet trivially. -/
theorem joint_injective_iff {R V W Z : Type*} [Ring R]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    [AddCommGroup Z] [Module R Z] (f : V →ₗ[R] W) (g : V →ₗ[R] Z) :
    Function.Injective (fun v : V => (f v, g v)) ↔
      ∀ v : V, f v = 0 → g v = 0 → v = 0 := by
  constructor
  · intro h v hf hg
    apply h
    simp [hf, hg]
  · intro h u v huv
    have hf : f u = f v := congrArg Prod.fst huv
    have hg : g u = g v := congrArg Prod.snd huv
    apply sub_eq_zero.mp
    apply h (u - v)
    · rw [map_sub, hf, sub_self]
    · rw [map_sub, hg, sub_self]

/-- Integer residual budget after retaining all first-factor arms. -/
theorem residual_budget (a D Q h : ℤ) :
    a * D ≤ Q * (a + h) ↔ a * (D - Q) ≤ Q * h := by
  constructor <;> intro h0 <;> nlinarith [h0]

end ResearchVerification.Friedland.ExtraArmKernel

#print axioms ResearchVerification.Friedland.ExtraArmKernel.joint_injective_iff
#print axioms ResearchVerification.Friedland.ExtraArmKernel.residual_budget
