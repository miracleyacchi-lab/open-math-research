import PaperGammaMovementRank1405
import PaperLinearKernelJet1405
import PaperLinearRankOpen1405
import SharedSpinePolynomialRankCurve

namespace RectangularH3.PaperPencil
open Module Matrix LinearMap Polynomial
noncomputable section
variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
variable {I O : Type*} [Fintype I] [Fintype O]

/-- Literal support map from the same columns, with their original labels. -/
def paperSupport1405 (K : I → Submodule ℂ W) (F : ∀ i, K i) :
    (I→ℂ) →ₗ[ℂ] W := Fintype.linearCombination ℂ (fun i => (F i).val)

/-- V24 7.1 consistency of movement of the actual span P:
for every X with ΓX∈P^h, all original relations of the F_i
are still relations modulo P of the actual X_i. The proof uses
the globally maximal ranks on the actual same kernel family,
rather than assuming consistency. -/
theorem paper_gamma_consistency1405
    (K : I → Submodule ℂ W) (Γ : Matrix O I ℂ) (F : ∀ i, K i)
    (P : Submodule ℂ W)
    (hspan : LinearMap.range (paperSupport1405 K F)=P)
    (hF : paperGammaMap1405 K Γ F=0)
    (hMax : ∀ Γ' : Matrix O I ℂ,
      finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ'))≤
        finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ)))
    (hSupportMax : ∀ (Γ' : Matrix O I ℂ) (F' : ∀ i, K i),
      finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ')) =
        finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ)) →
      paperGammaMap1405 K Γ' F'=0 →
      finrank ℂ (LinearMap.range (paperSupport1405 K F'))≤finrank ℂ P)
    (X : ∀ i, K i) (hX : X∈paperGammaX1405 K Γ P) :
    ∀ v : I→ℂ, paperSupport1405 K F v=0 → paperSupport1405 K X v∈P := by
  classical
  have hY (j : O) : ∃ v : I→ℂ, paperSupport1405 K F v =
      -(paperGammaMap1405 K Γ X j) := by
    have h := P.neg_mem ((paperGammaX_mem1405 K Γ P X).mp hX j)
    rw [←hspan] at h
    exact h
  choose V hV using hY
  let Δ : Matrix O I ℂ := fun j i=>V j i
  have hJet : paperGammaMap1405 K Γ X+paperGammaMap1405 K Δ F=0 := by
    funext j
    change paperGammaMap1405 K Γ X j+paperSupport1405 K F (V j)=0
    rw [hV]
    exact add_neg_cancel _
  have hRank (t : ℂ) :
      finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ+t • paperGammaMap1405 K Δ))≤
        finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ)) := by
    rw [←paperGammaMap_pencil1405]
    exact hMax _
  obtain ⟨curve,hcurve,h0,hProbe⟩ := paper_linear_kernel_jet1405
    (paperGammaMap1405 K Γ) (paperGammaMap1405 K Δ) hRank F X hF hJet
  let S (t : ℂ) := paperSupport1405 K (curve t)
  have hS0 : S 0=paperSupport1405 K F := by
    simp [S,h0]
  have hpoly (v : I→ℂ) (l : Dual ℂ W) : ∃ q : ℂ[X],
      (∀ t, q.eval t=l (S t v)) ∧ q.coeff 1=l (paperSupport1405 K X v) := by
    let probe : Dual ℂ (∀ i,K i) :=
      ∑ i, v i • ((l.comp (K i).subtype).comp (LinearMap.proj i))
    have hEval (Y : ∀ i,K i) : probe Y=l (paperSupport1405 K Y v) := by
      simp [probe,paperSupport1405,Fintype.linearCombination_apply,
        LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
    obtain ⟨q,hq,hq1⟩ := hProbe probe
    refine ⟨q,?_,?_⟩
    · intro t
      rw [hq,hEval]
    · rw [hq1,hEval]
  obtain ⟨T,hT,hTmax⟩ := paper_linear_pencil_rank_open1405
    (paperGammaMap1405 K Γ) (paperGammaMap1405 K Δ) hRank
  have hsGood (t : ℂ) (ht : t∈T) : finrank ℂ (LinearMap.range (S t))≤finrank ℂ P := by
    apply hSupportMax (Γ+t • Δ)
    · rw [paperGammaMap_pencil1405]
      exact hTmax t ht
    · rw [paperGammaMap_pencil1405]
      exact hcurve t
  have hsAll := paper_linear_rank_bound_from_probes1405 S
    (fun v l=>by obtain ⟨q,hq,_⟩ := hpoly v l; exact ⟨q,hq⟩)
    (finrank ℂ P) T hT hsGood
  have hsRank (t : ℂ) : finrank ℂ (LinearMap.range (S t))≤finrank ℂ (LinearMap.range (S 0)) := by
    rw [hS0,hspan]
    exact hsAll t
  intro v hv
  have he : v∈LinearMap.ker (S 0) := by
    rw [hS0,LinearMap.mem_ker]
    exact hv
  have hr := RectangularH3.SharedSpine.polynomial_rank_curve_maps_ker S
    (paperSupport1405 K X) hpoly hsRank he
  rw [hS0,hspan] at hr
  exact hr

#print axioms paper_gamma_consistency1405
end
end RectangularH3.PaperPencil
