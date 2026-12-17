import OuterNearReceiverGraph52
import Mathlib.LinearAlgebra.Quotient.Basic

namespace RectangularH3.PaperOuter44.Receiver
variable {F U C W G Q : Type} [Field F]
variable [AddCommGroup U] [Module F U] [AddCommGroup C] [Module F C]
variable [AddCommGroup W] [Module F W] [AddCommGroup G] [Module F G]
variable [AddCommGroup Q] [Module F Q]

/-- Explicit quotient annihilating the next owner. The subtraction
is the inverse shear, so the restriction on the old owner is exact. -/
def nextQuot (q : U →ₗ[F] Q) (shift : C →ₗ[F] U) : U × C →ₗ[F] Q :=
  q.comp ((LinearMap.id : U →ₗ[F] U).coprod (-shift))

@[simp] theorem nextQuot_apply (q : U →ₗ[F] Q) (shift : C →ₗ[F] U) (u : U) (c : C) :
    nextQuot q shift (u,c)=q (u-shift c) := by
  simp [nextQuot,sub_eq_add_neg]

theorem nextQuot_old (q : U →ₗ[F] Q) (shift : C →ₗ[F] U) (u : U) :
    nextQuot q shift (u,0)=q u := by simp

theorem nextQuot_surjective (q : U →ₗ[F] Q) (shift : C →ₗ[F] U)
    (hq : Function.Surjective q) : Function.Surjective (nextQuot q shift) := by
  intro z
  obtain ⟨u,hu⟩ := hq z
  exact ⟨(u,0), (nextQuot_old q shift u).trans hu⟩

/-- This is a subspace equality, not a comparison of dimensions. -/
theorem nextQuot_ker (e : W →ₗ[F] U) (q : U →ₗ[F] Q) (shift : C →ₗ[F] U)
    (hq : LinearMap.ker q=LinearMap.range e) :
    LinearMap.ker (nextQuot q shift)=LinearMap.range (graph e shift) := by
  ext z
  rcases z with ⟨u,c⟩
  rw [LinearMap.mem_ker,nextQuot_apply,←LinearMap.mem_ker,hq,
    LinearMap.mem_range,LinearMap.mem_range]
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨(w,c),?_⟩
    rw [graph_apply]
    exact Prod.ext ((eq_sub_iff_add_eq).mp hw) rfl
  · rintro ⟨⟨w,c'⟩,hw⟩
    have hc : c'=c := congrArg Prod.snd hw
    subst c'
    have hx : e w+shift c=u := congrArg Prod.fst hw
    exact ⟨w,(eq_sub_iff_add_eq).mpr hx⟩

/-- Canonical, rather than an abstract map with a kernel hypothesis. -/
theorem canonical_quotient_graph (e : W →ₗ[F] U) (shift : C →ₗ[F] U) :
    LinearMap.ker (nextQuot (LinearMap.range e).mkQ shift) =
      LinearMap.range (graph e shift) :=
  nextQuot_ker e (LinearMap.range e).mkQ shift (Submodule.ker_mkQ _)

/-- A full-owner graph term drops from a two-term perturbation row.
The right side gives the regular first-order coefficient, including
at zero, rather than evaluating a singular quotient at zero. -/
theorem projected_first_order (e : W →ₗ[F] U) (shift : C →ₗ[F] U)
    (v : W × C) (r : U × C) (ε : F) :
    nextQuot (LinearMap.range e).mkQ shift (graph e shift v + ε • r) =
      ε • nextQuot (LinearMap.range e).mkQ shift r := by
  let Q := nextQuot (LinearMap.range e).mkQ shift
  have h : graph e shift v ∈ LinearMap.ker Q := by
    change graph e shift v ∈ LinearMap.ker (nextQuot (LinearMap.range e).mkQ shift)
    rw [canonical_quotient_graph]
    exact ⟨v,rfl⟩
  change Q (graph e shift v + ε • r) = ε • Q r
  rw [map_add, LinearMap.mem_ker.mp h, zero_add, map_smul]

#print axioms canonical_quotient_graph
#print axioms projected_first_order
end RectangularH3.PaperOuter44.Receiver
