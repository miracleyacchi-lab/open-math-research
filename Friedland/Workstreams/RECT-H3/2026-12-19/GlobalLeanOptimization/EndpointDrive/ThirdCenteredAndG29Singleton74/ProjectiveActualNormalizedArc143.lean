import ProjectiveOuterFlagMotion143
import ProjectivePhysicalRecordJet143
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
namespace RectangularH3.Projective
open Matrix LinearMap Module Polynomial Filter
open scoped Topology
noncomputable section

theorem actual_outer_normalized_jet143 {V : Type*} [Fintype V]
    (N : Matrix V Unit ℂ[X]) (v : Matrix V Unit ℂ) (s : ℂ)
    (hN : pCoeff 1 N=s • atParam N 0+v) :
    HasDerivAt (fun t : ℂ => fun i : V => (N i ()).eval t / (1+t*s)) (v.col ()) 0 := by
  apply hasDerivAt_pi.2
  intro i
  have hc := congrFun (congrFun hN i) ()
  change (N i ()).coeff 1 = s*(N i ()).eval 0+v i () at hc
  have hd : HasDerivAt (fun t : ℂ => 1+t*s) s 0 := by
    simpa using (((hasDerivAt_id (0:ℂ)).mul_const s).const_add 1)
  have hh := ((N i ()).hasDerivAt (0:ℂ)).fun_div hd (by simp)
  refine hh.congr_deriv ?_
  change ((N i ()).derivative.eval 0 * (1 + 0*s) - (N i ()).eval 0 * s) /
    (1 + 0*s)^2 = v i ()
  simp only [derivative_at_origin,zero_mul,add_zero,one_pow,mul_one,div_one]
  rw [hc]
  ring

theorem actual_outer_normalized_arc143 {V : Type*} [Fintype V] [DecidableEq V]
    (N : Matrix V Unit ℂ[X]) (v : Matrix V Unit ℂ) (s : ℂ)
    (hN : pCoeff 1 N=s • atParam N 0+v)
    (Z : ℂ → Submodule ℂ (Module.Dual ℂ (V→ℂ)))
    (guard : ℂ[X]) (hg : guard.eval 0 ≠ 0)
    (hMem : ∀ t, guard.eval t ≠ 0 →
      dotProductEquiv ℂ V ((atParam N t).col ()) ∈ Z t) :
    ∃ L : ℂ → V → ℂ, L 0=(atParam N 0).col () ∧ HasDerivAt L (v.col ()) 0 ∧
      ∀ᶠ t in 𝓝 (0:ℂ), dotProductEquiv ℂ V (L t) ∈ Z t := by
  refine ⟨fun t i => (N i ()).eval t / (1+t*s),?_,actual_outer_normalized_jet143 N v s hN,?_⟩
  · funext i
    change (N i ()).eval 0 / (1+0*s)=(N i ()).eval 0
    simp
  · filter_upwards [(guard.hasDerivAt (0:ℂ)).continuousAt.eventually_ne hg] with t ht
    have hm := hMem t ht
    have h : (fun i => (N i ()).eval t / (1+t*s)) =
        (1+t*s)⁻¹ • (atParam N t).col () := by
      funext i
      change (N i ()).eval t / (1+t*s)=(1+t*s)⁻¹*(N i ()).eval t
      rw [div_eq_mul_inv,mul_comm]
    rw [h,map_smul]
    exact (Z t).smul_mem _ hm
#print axioms actual_outer_normalized_arc143
#print axioms actual_outer_normalized_jet143
end
end RectangularH3.Projective
