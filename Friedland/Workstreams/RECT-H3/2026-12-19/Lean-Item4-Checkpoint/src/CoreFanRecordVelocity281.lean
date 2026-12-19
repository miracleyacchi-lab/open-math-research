import CoreFanActualPrescriptions195

/-! Vertical scalar velocities are the actual private-slot prescription
with the same fixed lambda. This isolates the derivative calculation
needed to combine scalar and graph record dominance. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix
open scoped BigOperators
noncomputable section

def fanScalarVelocity281 {I Q : Type*} [Fintype Q]
    {B h : ℕ} (lambda : ℂ)
    (Fcore : Fin h → Matrix Q (Fin B) ℂ)
    (Fbase : I → Matrix Q (Fin B) ℂ) :
    (I → Fin h × Fin B → ℂ) →ₗ[ℂ] (I → Q → ℂ) :=
  LinearMap.pi fun i => ((Matrix.of (fun j (v : Fin h × Fin B) =>
    Fbase i j v.2+lambda*Fcore v.1 j v.2)).mulVecLin).comp (LinearMap.proj i)

theorem fan_scalar_velocity_onto281 {I Q : Type*}
    [Fintype I] [Fintype Q] [DecidableEq Q] {B h : ℕ}
    (Fcore : Fin h → Matrix Q (Fin B) ℂ) (Fbase : I → Matrix Q (Fin B) ℂ)
    (hCore : Function.Surjective
      (Matrix.of (fun j (v : Fin h × Fin B) => Fcore v.1 j v.2)).mulVec) :
    ∃ lambda : ℂ, lambda≠0 ∧ Function.Surjective (fanScalarVelocity281 lambda Fcore Fbase) := by
  classical
  let A (i : I) : Matrix Q (Fin h × Fin B) ℂ := fun j v => Fbase i j v.2
  let D : Matrix Q (Fin h × Fin B) ℂ := fun j v => Fcore v.1 j v.2
  obtain ⟨lambda,hl,hs⟩ := common_lambda_surjective195 A D hCore
  refine ⟨lambda,hl,?_⟩
  intro y
  choose u hu using fun i => hs i (y i)
  exact ⟨u,funext hu⟩

theorem fan_joint_velocity281 {K T X Y V : Type*} [Field K]
    [AddCommGroup T] [Module K T] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] [AddCommGroup V] [Module K V]
    (horizontal : T →ₗ[K] Y) (scalar : T →ₗ[K] X)
    (vertical : V →ₗ[K] T) (payload : V →ₗ[K] X)
    (hh : Function.Surjective horizontal)
    (hV : horizontal.comp vertical=0)
    (hS : scalar.comp vertical=payload)
    (hp : Function.Surjective payload) :
    Function.Surjective (horizontal.prod scalar) := by
  rintro ⟨y,x⟩
  obtain ⟨t,ht⟩ := hh y
  obtain ⟨v,hv⟩ := hp (x-scalar t)
  have h0 := LinearMap.congr_fun hV v
  have h1 := LinearMap.congr_fun hS v
  change horizontal (vertical v)=0 at h0
  change scalar (vertical v)=payload v at h1
  refine ⟨t+vertical v,Prod.ext ?_ ?_⟩
  · change horizontal (t+vertical v)=y
    rw [map_add,ht,h0,add_zero]
  · change scalar (t+vertical v)=x
    rw [map_add,h1,hv]
    abel

#print axioms fan_scalar_velocity_onto281
#print axioms fan_joint_velocity281
end
end RectangularH3.FortyEight.SmallWide
