import CoreFanActualFlagWidth320
import CoreFanCoefficientPhysicalWidth509

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial
noncomputable section

private theorem submodule_exact_frame609 {Q : Type*} [Fintype Q] (K : Submodule ℂ (Q → ℂ))
    (d : ℕ) (hd : finrank ℂ K=d) :
    ∃ B : Matrix Q (Fin d) ℂ, Function.Injective B.mulVecLin ∧ range B.mulVecLin=K := by
  classical
  let b := (Module.finBasis ℂ K).reindex (finCongr hd)
  let D := K.subtype.comp b.equivFun.symm.toLinearMap
  let B := D.toMatrix'
  have hB : B.mulVecLin=D := Matrix.toLin'_toMatrix' D
  refine ⟨B,?_,?_⟩
  · rw [hB]
    exact K.subtype_injective.comp b.equivFun.symm.injective
  · rw [hB,LinearMap.range_comp,LinearMap.range_eq_top.mpr b.equivFun.symm.surjective,
      Submodule.map_top,Submodule.range_subtype]

private theorem finite_inj_comap_frame609 {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (F : V →ₗ[ℂ] W) (hF : Function.Injective F)
    (S : Submodule ℂ W) (hS : S≤range F) :
    (S.comap F).map F=S ∧ finrank ℂ (S.comap F)=finrank ℂ S := by
  have h : (S.comap F).map F=S := by
    rw [Submodule.map_comap_eq,inf_eq_right.mpr hS]
  exact ⟨h, (Submodule.equivMapOfInjective F hF (S.comap F)).finrank_eq.trans
    (congrArg (fun K : Submodule ℂ W => finrank ℂ K) h)⟩

set_option maxHeartbeats 300000 in
theorem actual_nested_base_frames609 {a b c r w g : ℕ} {σ Q : Type*} [Fintype Q] [DecidableEq Q]
    (inc : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ) (x : σ → ℂ)
    (M : (Fin a × Fin b → ℂ) →ₗ[ℂ] (Q → ℂ)) (hM : Function.Surjective M)
    (hKer : ker M=rawRadialSpan313 (x ∘ inc))
    (hDim : finrank ℂ (actualCoefficient460 inc f x ∅)=w+g)
    (hWidth :
      let R := rawRadialSpan313 (x ∘ inc)
      let S := extendedContact308 inc f x
      ∀ i : Fin r, finrank ℂ (range ((S.map R.mkQ).mkQ.comp
        ((rawPairTangent313 (x ∘ inc) i).map R.mkQ).subtype))=w) :
    let tr := (dotProductEquiv ℂ (Fin a × Fin b)).symm.toLinearMap.comp
      (M.dualMap.comp (dotProductEquiv ℂ Q).toLinearMap)
    ∃ (F : Matrix Q (Fin (w+g)) ℂ) (B : Fin r → Matrix (Fin (w+g)) (Fin g) ℂ),
      Function.Injective F.mulVecLin ∧
      range (tr.comp F.mulVecLin)=actualCoefficient460 inc f x ∅ ∧
      ∀ i, Function.Injective (B i).mulVecLin ∧
        range ((tr.comp F.mulVecLin).comp (B i).mulVecLin)=actualCoefficient460 inc f x {i} := by
  classical
  dsimp only
  let D := dotProductEquiv ℂ (Fin a × Fin b)
  let T := (D.symm.toLinearMap).comp (M.dualMap.comp (dotProductEquiv ℂ Q).toLinearMap)
  let K := actualCoefficient460 inc f x ∅
  have hTi : Function.Injective T :=
    D.symm.injective.comp ((LinearMap.dualMap_injective_of_surjective hM).comp
      (dotProductEquiv ℂ Q).injective)
  have hK : K≤range T := by
    intro z hz
    have hz' : D z∈(extendedContact308 inc f x).dualAnnihilator := hz.1
    have hrad := fan_actual_contact_contains_radial320 inc f x
    have hD : D z∈range M.dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,hKer]
      exact (Submodule.mem_dualAnnihilator _).mpr fun u hu =>
        (Submodule.mem_dualAnnihilator _).mp hz' u (hrad hu)
    obtain ⟨l,hl⟩ := hD
    refine ⟨(dotProductEquiv ℂ Q).symm l,?_⟩
    change D.symm (M.dualMap ((dotProductEquiv ℂ Q) ((dotProductEquiv ℂ Q).symm l)))=z
    rw [LinearEquiv.apply_symm_apply,hl,LinearEquiv.symm_apply_apply]
  obtain ⟨hKR,hKD⟩ := finite_inj_comap_frame609 T hTi K hK
  obtain ⟨F,hFi,hFR⟩ := submodule_exact_frame609 (K.comap T) (w+g) (hKD.trans hDim)
  let G := T.comp F.mulVecLin
  have hGi : Function.Injective G := hTi.comp hFi
  have hGR : range G=K := by rw [show G=T.comp F.mulVecLin from rfl,LinearMap.range_comp,hFR,hKR]
  have hEach (i : Fin r) :
      ∃ B : Matrix (Fin (w+g)) (Fin g) ℂ, Function.Injective B.mulVecLin ∧
          range (G.comp B.mulVecLin)=actualCoefficient460 inc f x {i} := by
    let S := actualCoefficient460 inc f x {i}
    have hS : S≤range G := by
      rw [hGR]
      intro z hz
      change z ∈ actualCoefficient460 inc f x ∅
      exact ⟨hz.1, (Submodule.mem_iInf _).mpr fun j => (Finset.notMem_empty _ j.property).elim⟩
    obtain ⟨hSR,hSD⟩ := finite_inj_comap_frame609 G hGi S hS
    have hN := actual_coefficient_physical_width509 inc f x i
    dsimp only at hN hWidth
    rw [hWidth i,hDim] at hN
    have hSi : finrank ℂ S=g := by
      change finrank ℂ S+w=w+g at hN
      omega
    obtain ⟨B,hBi,hBR⟩ := submodule_exact_frame609 (S.comap G) g (hSD.trans hSi)
    exact ⟨B,hBi,by rw [LinearMap.range_comp,hBR,hSR]⟩
  choose B hBi hBR using hEach
  exact ⟨F,B,hFi,hGR,fun i => ⟨hBi i,hBR i⟩⟩

#print axioms actual_nested_base_frames609
end
end RectangularH3.FortyEight.SmallWide
