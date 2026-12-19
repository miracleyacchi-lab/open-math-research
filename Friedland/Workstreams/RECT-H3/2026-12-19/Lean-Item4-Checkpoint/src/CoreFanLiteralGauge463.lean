import CoreFanLiteralDefect293

namespace RectangularH3.FortyEight.SmallWide
open Matrix Module LinearMap
noncomputable section
def literalGauge463 {a b c r : ℕ} (m : Mark293 a b c r) :
    (Fin r → ℂ × ℂ) →ₗ[ℂ] (Arm293 a b c r → ℂ) :=
  LinearMap.pi fun p =>
    let l := (LinearMap.fst ℂ ℂ ℂ).comp (LinearMap.proj p.1)
    let r' := (LinearMap.snd ℂ ℂ ℂ).comp (LinearMap.proj p.1)
    match p.2 with
    | .inl i => m.x p.1 i • l
    | .inr (.inl j) => m.y p.1 j • r'
    | .inr (.inr k) => (-m.z p.1 k) • (l+r')

theorem literalGauge_injective463 {a b c r : ℕ} (m : Mark293 a b c r)
    (hx : ∀ i, ∃ j, m.x i j≠0) (hy : ∀ i, ∃ j, m.y i j≠0) :
    Function.Injective (literalGauge463 m) := by
  intro u v h
  funext i
  apply Prod.ext
  · obtain ⟨j,hj⟩ := hx i
    have hh := congrFun h ((i,.inl j) : Arm293 a b c r)
    change m.x i j * (u i).1=m.x i j*(v i).1 at hh
    exact mul_left_cancel₀ hj hh
  · obtain ⟨j,hj⟩ := hy i
    have hh := congrFun h ((i,.inr (.inl j)) : Arm293 a b c r)
    change m.y i j * (u i).2=m.y i j*(v i).2 at hh
    exact mul_left_cancel₀ hj hh

theorem literalGauge_left_null463 {a b c r : ℕ} (m : Mark293 a b c r)
    (u : Fin r → ℂ × ℂ) : (literalJac293 m).transpose *ᵥ literalGauge463 m u=0 := by
  funext p
  rw [literalJac_apply293]
  apply Finset.sum_eq_zero
  intro i _
  change (m.x i p.1.1*(u i).1)*(m.y i p.1.2*m.z i p.2) +
    m.x i p.1.1*(m.y i p.1.2*(u i).2*m.z i p.2) +
    m.x i p.1.1*(m.y i p.1.2*((-m.z i p.2)*((u i).1+(u i).2)))=0
  ring

#print axioms literalGauge_left_null463
end
end RectangularH3.FortyEight.SmallWide
