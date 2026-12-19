import CoreFanHighChartTests596
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module
noncomputable section
set_option maxHeartbeats 220000 in
theorem high_chart_actual_column_terminal_scratch
    {a b c w g k p s n : ℕ} {O T U C : Type} {Vdual : Type*} [Fintype C] [Fintype O] [DecidableEq O]
    [AddCommGroup T] [Module ℂ T] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup Vdual] [Module ℂ Vdual]
    (hw : 0<w) (hwL : w<L a b) (hg : 0<g) (hE : w+g≤deficit a b c)
    (hk : k≤L a b-w) (hCell : Fintype.card C=k*(L a b-k+1))
    (hFee : coreFanFee276 a b c w g (k*(L a b-w-k+1)*g))
    (mark : Fin k ↪ Fin p) (F : FanPrivate344 (Fin k) O (Fin n))
    (P : Fin k → Matrix (Fin n) O ℂ)
    (J : T →ₗ[ℂ] (((ReserveNonmark192 mark s × O) → ℂ) × range (fanPrivateProject344 F P)))
    (hJ : Function.Surjective J)
    (cells : C ↪ PhysicalMixedCell387 mark s n) (owner : C → Fin k) (base : C → O → ℂ)
    (Z : Matrix O (Fin (w+g)) ℂ) (V : Matrix O (Fin (deficit a b c-(w+g))) ℂ)
    (L₀ : Matrix (Fin (w+g)) O ℂ) (π : Matrix (Fin (deficit a b c-(w+g))) O ℂ)
    (B : Fin k → Matrix (Fin (w+g)) (Fin g) ℂ)
    (K : Fin k → Matrix (Fin (w+g)) (Fin w) ℂ)
    (R : Fin k → Matrix (Fin g) (Fin (w+g)) ℂ)
    (S : Fin k → Matrix (Fin w) (Fin (w+g)) ℂ)
    (hOuter : Z*L₀+V*π=1) (hInner : ∀ i, B i*R i+K i*S i=1)
    (hL : L₀*Z=1) (hR : ∀ i, R i*B i=1)
    (hBase : ∀ i j, base i ⬝ᵥ (Z*B (owner i)).col j=0)
    (dZ : U →ₗ[ℂ] Matrix (Fin (deficit a b c-(w+g))) (Fin (w+g)) ℂ)
    (W Zflag : Submodule ℂ Vdual) (e : W ≃ₗ[ℂ] (O → ℂ))
    (hF : Function.Injective Z.mulVecLin)
    (eZ : Zflag ≃ₗ[ℂ] range Z.mulVecLin)
    (eQ : (W ⧸ Zflag.comap W.subtype) ≃ₗ[ℂ] ((O → ℂ) ⧸ range Z.mulVecLin))
    (hQ : ∀ z : W, eQ ((Zflag.comap W.subtype).mkQ z) = (range Z.mulVecLin).mkQ (e z))
    (dActual : U →ₗ[ℂ] (Zflag →ₗ[ℂ] (W ⧸ Zflag.comap W.subtype)))
    (hRank : finrank ℂ (range dZ)=finrank ℂ (range dActual))
    (hActualCharge : 1+expected a b c*w≤finrank ℂ (range dActual)+c*finrank ℂ Zflag)
    (hChart : ∀ u (A : Matrix O (Fin (w+g)) ℂ),
      (∀ x, eQ (dActual u (eZ.symm (LinearEquiv.ofInjective Z.mulVecLin hF x))) =
        (range Z.mulVecLin).mkQ (A *ᵥ x)) → dZ u = π*A)
    (hReal : ∀ v : T × PhysicalPrivateGen388 k n,
      ∃ (A : Matrix O (Fin (w+g)) ℂ) (H : Fin k → Matrix O (Fin g) ℂ),
        (∀ i, π*H i=(π*A)*B i) ∧
        ∀ i j, physicalMixedRestoreDerivative388 mark F P J v (cells i) ⬝ᵥ
          (Z*B (owner i)).col j + base i ⬝ᵥ (H (owner i)).col j=0)
    (hVertArc : ∀ u : U,
      ∃ (A : Matrix O (Fin (w+g)) ℂ) (H : Fin k → Matrix O (Fin g) ℂ),
        (∀ j, dActual u (eZ.symm (LinearEquiv.ofInjective Z.mulVecLin hF (Pi.single j 1))) =
          (Zflag.comap W.subtype).mkQ (e.symm (A.col j))) ∧ (∀ i, π*H i=(π*A)*B i) ∧
        ∀ i j, base i ⬝ᵥ (H (owner i)).col j=0) :
    CoreFanChargedObstruction206 a b c := by
  classical
  have hDim : finrank ℂ Zflag=w+g := by
    rw [(eZ.trans (LinearEquiv.ofInjective Z.mulVecLin hF).symm).finrank_eq,
      Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have hCharge : 1+expected a b c*w≤finrank ℂ (range dZ)+c*(w+g) := by
    rw [hRank,← hDim]
    exact hActualCharge
  refine high_chart_pointwise_charge596 hw hwL hg hE hk hCell hFee mark F P J hJ cells owner base
    Z V L₀ π B K R S hOuter hInner hL hR hBase dZ hCharge hReal ?_
  intro u
  obtain ⟨A,H,hCol,hRel,hZero⟩ := hVertArc u
  let a := eZ.symm.toLinearMap.comp (LinearEquiv.ofInjective Z.mulVecLin hF).toLinearMap
  let f := eQ.toLinearMap.comp ((dActual u).comp a)
  let target := (range Z.mulVecLin).mkQ.comp A.mulVecLin
  have he : f = target := by
    apply (Pi.basisFun ℂ (Fin (w+g))).ext
    intro i
    rw [Pi.basisFun_apply]
    change eQ (dActual u (eZ.symm (LinearEquiv.ofInjective Z.mulVecLin hF (Pi.single i 1)))) =
      (range Z.mulVecLin).mkQ (A *ᵥ Pi.single i 1)
    rw [hCol,hQ,LinearEquiv.apply_symm_apply,Matrix.mulVec_single_one]
  exact ⟨A,H,(hChart u A (fun x => LinearMap.congr_fun he x)).symm,hRel,hZero⟩

#print axioms high_chart_actual_column_terminal_scratch
end
end RectangularH3.FortyEight.SmallWide
