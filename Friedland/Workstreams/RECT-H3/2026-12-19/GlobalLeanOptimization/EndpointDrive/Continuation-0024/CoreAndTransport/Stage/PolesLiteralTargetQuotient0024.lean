import PolesLiteralTargetKernel
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace RectangularH3.FiveCorePoles
open Matrix LinearMap Module

variable {K : Type*} [Field K] [CharZero K]

noncomputable def polesLiteralTargetLin (f : Fin 3 → K) :
    (Fin 6 → K) × K →ₗ[K] (Fin 3 → K) :=
  (polesFirstSix : Matrix (Fin 3) (Fin 6) K).mulVecLin.coprod
    (LinearMap.toSpanSingleton K (Fin 3 → K) f)

theorem poles_literal_target_lin_apply (f : Fin 3 → K) (b : (Fin 6 → K) × K) :
    polesLiteralTargetLin f b = polesRawTarget f b := rfl

noncomputable def polesLiteralFreeLin :
    (Fin 6 → K) × K →ₗ[K] (Fin 3 → K) × K :=
  ((LinearMap.pi fun i : Fin 3 =>
    (LinearMap.proj (⟨3+i.val,by have := i.isLt; omega⟩ : Fin 6)).comp
      (LinearMap.fst K (Fin 6 → K) K)).prod (LinearMap.snd K (Fin 6 → K) K))

theorem poles_literal_free_lin_apply (b : (Fin 6 → K) × K) :
    polesLiteralFreeLin b = (polesTargetFree b.1,b.2) := by
  apply Prod.ext
  · funext i
    fin_cases i <;> rfl
  · rfl

/-- The actual original target map has a four-dimensional kernel;
coordinates 3–5 and the seventh give its exact linear chart. -/
noncomputable def polesLiteralTargetKernelEquiv (f : Fin 3 → K) :
    LinearMap.ker (polesLiteralTargetLin f) ≃ₗ[K] (Fin 3 → K) × K := by
  refine LinearEquiv.ofBijective
    (polesLiteralFreeLin.comp (LinearMap.ker (polesLiteralTargetLin f)).subtype) ⟨?_,?_⟩
  · intro x y h
    have hrx : polesTargetKernelLift f (polesTargetFree x.val.1) x.val.2 = x.val :=
      poles_target_kernel_lift_complete f x.val ((poles_literal_target_lin_apply f x.val).symm.trans x.property)
    have hry : polesTargetKernelLift f (polesTargetFree y.val.1) y.val.2 = y.val :=
      poles_target_kernel_lift_complete f y.val ((poles_literal_target_lin_apply f y.val).symm.trans y.property)
    have h' : polesLiteralFreeLin x.val = polesLiteralFreeLin y.val := h
    rw [poles_literal_free_lin_apply,poles_literal_free_lin_apply] at h'
    apply Subtype.ext
    rw [← hrx,← hry,congrArg Prod.fst h',congrArg Prod.snd h']
  · rintro ⟨p,s⟩
    let z := polesTargetKernelLift f p s
    have hz : polesLiteralTargetLin f z=0 :=
      (poles_literal_target_lin_apply f z).trans (poles_target_kernel_lift_zero f p s)
    refine ⟨⟨z,hz⟩,?_⟩
    change polesLiteralFreeLin z = (p,s)
    rw [poles_literal_free_lin_apply,poles_target_lift_free]
    rfl

theorem poles_literal_target_kernel_dim (f : Fin 3 → K) :
    finrank K (LinearMap.ker (polesLiteralTargetLin f)) = 4 := by
  rw [(polesLiteralTargetKernelEquiv f).finrank_eq,Module.finrank_prod,
    Module.finrank_pi_fintype,Module.finrank_self]
  simp

#print axioms poles_literal_target_kernel_dim
end RectangularH3.FiveCorePoles
