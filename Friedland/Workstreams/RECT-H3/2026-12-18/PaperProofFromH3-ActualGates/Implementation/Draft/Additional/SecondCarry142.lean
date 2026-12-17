import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Prod
namespace RectangularH3.Second
variable {K In Fresh W Out U : Type*} [Field K]
  [AddCommGroup In] [Module K In]
  [AddCommGroup Fresh] [Module K Fresh]
  [AddCommGroup W] [Module K W]
  [AddCommGroup Out] [Module K Out]
  [AddCommGroup U] [Module K U]
def extendBlock (incoming : In →ₗ[K] W) (fresh : Fresh →ₗ[K] W)
    (contract : W →ₗ[K] Out) : In × Fresh →ₗ[K] Out :=
  contract.comp (incoming.coprod fresh)
theorem carry_step
    (incoming : In →ₗ[K] W) (fresh : Fresh →ₗ[K] W)
    (contract : W →ₗ[K] Out) (last : Fresh →ₗ[K] W)
    (B : U →ₗ[K] (In × Fresh))
    (hB : LinearMap.range B = LinearMap.ker (extendBlock incoming fresh contract))
    (hLast : Function.Injective (last.comp ((LinearMap.snd K In Fresh).comp B))) :
    let carry := last.comp ((LinearMap.snd K In Fresh).comp B)
    Function.Injective carry ∧
      (∀ v : In × Fresh, extendBlock incoming fresh contract v = 0 ↔
        ∃ u : U, B u = v) ∧
      (∀ w : W, (∃ v : In × Fresh, extendBlock incoming fresh contract v = 0 ∧ last v.2 = w) ↔
        ∃ u : U, carry u = w) := by
  have hv : ∀ v : In × Fresh, extendBlock incoming fresh contract v = 0 ↔
      ∃ u : U, B u = v := by
    intro v
    rw [← LinearMap.mem_ker, ← hB]
    rfl
  refine ⟨hLast, hv, ?_⟩
  intro w
  constructor
  · rintro ⟨v,hv',hw⟩
    obtain ⟨u, rfl⟩ := (hv v).mp hv'
    exact ⟨u, hw⟩
  · rintro ⟨u, hu⟩
    exact ⟨B u, (hv _).mpr ⟨u, rfl⟩, hu⟩
theorem terminal_step
    (incoming : In →ₗ[K] W) (fresh : Fresh →ₗ[K] W)
    (contract : W →ₗ[K] Out)
    (h : LinearMap.ker (extendBlock incoming fresh contract) = ⊥) :
    ∀ v : In × Fresh, extendBlock incoming fresh contract v = 0 → v = 0 := by
  intro v hv
  exact (LinearMap.ker_eq_bot.mp h) (hv.trans (map_zero _).symm)
#print axioms carry_step
#print axioms terminal_step
end RectangularH3.Second
