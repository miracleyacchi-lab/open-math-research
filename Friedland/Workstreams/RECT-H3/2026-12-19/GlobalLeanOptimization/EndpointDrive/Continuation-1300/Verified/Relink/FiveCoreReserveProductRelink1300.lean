import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace RectangularH3.FiveCorePoles.Cotangent

open scoped BigOperators
open Module

def reserveProductImage {I U V W Z : Type*} [Fintype I]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]
    (F : I → U →ₗ[ℂ] W) (C : I → V →ₗ[ℂ] W) (ψ : I → V →ₗ[ℂ] Z)
    (x : I → ℂ) (u : U) (v : V) : W × Z :=
  ((∑ i, x i • F i u) + ∑ i, x i • C i v, ∑ i, x i • ψ i v)

theorem three_slot_exact_scalar_lift {I S U V W Z : Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]
    (F : I → U →ₗ[ℂ] W) (C : I → V →ₗ[ℂ] W) (ψ : I → V →ₗ[ℂ] Z)
    (spare : I) (base : I → ℂ) (v : V)
    (owner : S → I) (slot : S → U) (scale : ℂ)
    (hslot : ∀ l, F spare (slot l) = scale • F (owner l) (slot l))
    (hscalar : (∑ i, ((Pi.single spare (1:ℂ) : I → ℂ) + base) i • ψ i v) = 0)
    (hload : (∑ l, (scale • F (owner l) (slot l) + ∑ i, base i • F i (slot l))) =
      ∑ i, ((Pi.single spare (1:ℂ) : I → ℂ) + base) i • C i v) :
    reserveProductImage F C ψ (Pi.single spare 1 + base) (-(∑ l, slot l)) v = 0 := by
  classical
  apply Prod.ext
  · simp only [reserveProductImage, Prod.fst_zero, map_neg, smul_neg,
      Finset.sum_neg_distrib]
    rw [← hload]
    apply neg_add_eq_zero.mpr
    simp only [map_sum, Finset.smul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply]
    simp [hslot l]
  · exact hscalar

theorem reserve_product_family_kernel {U V W H S : Type*}
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [Fintype H] [Fintype S]
    (P : U × V →ₗ[ℂ] W) (co : H → U) (corr : S → U) (sc : S → V)
    (hco : LinearIndependent ℂ co) (hsc : LinearIndependent ℂ sc)
    (hzco : ∀ h, P (co h,0) = 0) (hzsc : ∀ s, P (corr s,sc s) = 0)
    (hc : finrank ℂ (LinearMap.ker P) = Fintype.card H + Fintype.card S) :
    Submodule.span ℂ (Set.range (Sum.elim (fun h => (co h,0)) (fun s => (corr s,sc s)))) =
      LinearMap.ker P := by
  classical
  let f : H ⊕ S → U × V := Sum.elim (fun h => (co h,0)) (fun s => (corr s,sc s))
  have hi : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff] at hco hsc ⊢
    intro c h
    rw [Fintype.sum_sum_type] at h
    have hR : ∑ s, c (.inr s) • sc s = 0 := by
      have z := congrArg (LinearMap.snd ℂ U V) h
      simpa [f, map_add, map_sum, map_smul] using z
    have hr := hsc _ hR
    have hL : ∑ j, c (.inl j) • co j = 0 := by
      have z := congrArg (LinearMap.fst ℂ U V) h
      simpa [f, map_add, map_sum, map_smul, hr] using z
    intro s
    cases s with
    | inl j => exact hco _ hL j
    | inr j => exact hr j
  change Submodule.span ℂ (Set.range f) = LinearMap.ker P
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact LinearMap.mem_ker.mpr (Sum.recOn (motive := fun s => P (f s) = 0) i hzco hzsc)
  · rw [finrank_span_eq_card hi, Fintype.card_sum, hc]

#print axioms three_slot_exact_scalar_lift
#print axioms reserve_product_family_kernel
end RectangularH3.FiveCorePoles.Cotangent
