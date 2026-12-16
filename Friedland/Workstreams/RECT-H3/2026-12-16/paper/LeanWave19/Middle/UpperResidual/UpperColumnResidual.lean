import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Module.Pi

/-!
EXCEPTIONAL_COLUMNS §3, independent of the pivot chart: if there is one
surviving output, private covectors are automatically zero. For many
surviving outputs use the *joint* quotient map on the private list.
-/
namespace RectangularH3.Packet.Upper.Columns
open scoped BigOperators

variable {K X U C : Type*} [Field K]
  [AddCommGroup X] [Module K X] [AddCommGroup U] [Module K U]
  [AddCommGroup C] [Module K C]

/-- The exceptional coefficient of the marked second vector is nonzero,
and the first-axis quotient is surjective. Varying the actual first
factor thus annihilates the entire surviving output dual. -/
theorem one_private_zero (F : X →ₗ[K] U) (hF : Function.Surjective F)
    {ν : K} (hν : ν≠0) (φ : U →ₗ[K] K)
    (h : ∀ x, φ (ν • F x)=0) :
    φ=0 := by
  ext u
  obtain ⟨x,hx⟩ := hF (ν⁻¹ • u)
  have e := h x
  rwa [hx,smul_smul,mul_inv_cancel₀ hν,one_smul] at e

variable {P S : Type*} [Fintype P]

/-- Coordinate form of the simultaneous private test. Central components
disappear after quotienting by the actual central image. The premise is
exactly injectivity on the permitted profile space, not separately on
each exceptional column. -/
theorem joint_private_then_center (F : C →ₗ[K] U) (hF : Function.Injective F)
    (p : P → U) (c : S → C) (β : P → S → K) (allowed : (P → S → K) → Prop)
    (hβ : allowed β)
    (eqn : ∀ s, F (c s) + ∑ i, β i s • p i = 0)
    (test : ∀ τ, allowed τ →
      (∀ s, ∑ i, τ i s • ((LinearMap.range F).mkQ (p i)) = 0) → τ=0) :
    β=0 ∧ c=0 := by
  classical
  let Q := (LinearMap.range F).mkQ
  have eQ (s : S) : ∑ i, β i s • Q (p i)=0 := by
    have h := congrArg Q (eqn s)
    have hi : Q (F (c s))=0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self _ _)
    simpa [hi] using h
  have h0 := test β hβ eQ
  refine ⟨h0,funext fun s => hF ?_⟩
  simpa [h0] using eqn s

/-- Complete residual elimination for a single surviving output,
even when the original central equations use the full output space. -/
theorem one_column_residual {V : Type*} [AddCommGroup V] [Module K V]
    (central : C →ₗ[K] V) (hC : Function.Injective central)
    (F : X →ₗ[K] U) (hF : Function.Surjective F)
    (ν : P → K) (hν : ∀ i, ν i≠0)
    (φ : P → U →ₗ[K] K) (privateVector : P → V)
    (hprivate : ∀ i x, φ i (ν i • F x)=0) (c : U → C)
    (eqn : ∀ u, central (c u)+∑ i, φ i u • privateVector i=0) :
    φ=0 ∧ c=0 := by
  classical
  have hφ : φ=0 := funext fun i => one_private_zero F hF (hν i) _ (hprivate i)
  refine ⟨hφ,funext fun u => hC ?_⟩
  simpa [hφ] using eqn u

#print axioms one_private_zero
#print axioms joint_private_then_center
#print axioms one_column_residual
end RectangularH3.Packet.Upper.Columns
