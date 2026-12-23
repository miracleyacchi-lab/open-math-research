import PaperContactD1Lower1405
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic

namespace RectangularH3.PaperPencil
open Module Matrix LinearMap Polynomial

noncomputable section
variable {E I O H : Type} [Fintype E] [Fintype I] [Fintype O] [Fintype H] [DecidableEq H]

/-- The actual support columns, with fixed label combinations C and a
normalized base pivot, have a single polynomial curve from the literal
Gamma/F kernel for every original movement X.  At almost every regular
parameter their span is the entire true support. -/
theorem paper_gamma_support_curve1520
    (K : I→Submodule ℂ (E→ℂ)) (Γ : Matrix O I ℂ) (F : ∀i,K i)
    (P : Submodule ℂ (E→ℂ))
    (hspan : LinearMap.range (paperSupport1405 K F)=P)
    (hF : paperGammaMap1405 K Γ F=0)
    (hMax : ∀ Γ' : Matrix O I ℂ, finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ'))≤
      finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ)))
    (hSupportMax : ∀ (Γ' : Matrix O I ℂ) (F' : ∀i,K i),
      finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ')) =
        finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ)) →
      paperGammaMap1405 K Γ' F'=0 →
      finrank ℂ (LinearMap.range (paperSupport1405 K F'))≤finrank ℂ P)
    (C : H→I→ℂ) (e : H→E)
    (hPivot : Matrix.of (fun h j=>paperSupport1405 K F (C j) (e h))=(1 : Matrix H H ℂ))
    (hp : finrank ℂ P=Fintype.card H)
    (X : ∀i,K i) (hX : X∈paperGammaX1405 K Γ P) :
    ∃ V : Matrix E H ℂ[X], ∃ T : Set ℂ,
      T.Infinite ∧
      (∀ z j,(V z j).eval 0=paperSupport1405 K F (C j) z) ∧
      (∀ z j,(V z j).coeff 1=paperSupport1405 K X (C j) z) ∧
      (∀ t∈T,∃ (Γ' : Matrix O I ℂ) (F' : ∀i,K i),
        finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ')) =
          finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ)) ∧
        paperGammaMap1405 K Γ' F'=0 ∧
        (V.map (Polynomial.evalRingHom t)).rank=Fintype.card H ∧
        LinearMap.range (V.map (Polynomial.evalRingHom t)).mulVecLin =
          LinearMap.range (paperSupport1405 K F')) := by
  classical
  have hY (j : O) : ∃ v : I→ℂ, paperSupport1405 K F v =
      -(paperGammaMap1405 K Γ X j) := by
    have h := P.neg_mem ((paperGammaX_mem1405 K Γ P X).mp hX j)
    rw [←hspan] at h
    exact h
  choose A hA using hY
  let Δ : Matrix O I ℂ := fun j i=>A j i
  have hJet : paperGammaMap1405 K Γ X+paperGammaMap1405 K Δ F=0 := by
    funext j
    change paperGammaMap1405 K Γ X j+paperSupport1405 K F (A j)=0
    rw [hA]
    exact add_neg_cancel _
  have hRank (t : ℂ) : finrank ℂ
      (LinearMap.range (paperGammaMap1405 K Γ+t • paperGammaMap1405 K Δ))≤
      finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ)) := by
    rw [←paperGammaMap_pencil1405]
    exact hMax _
  obtain ⟨curve,hcurve,h0,hProbe⟩ := paper_linear_kernel_jet1405
    (paperGammaMap1405 K Γ) (paperGammaMap1405 K Δ) hRank F X hF hJet
  let probe (z : E) (j : H) : Dual ℂ (∀i,K i) :=
    ∑ i, C j i • ((LinearMap.proj z).comp ((K i).subtype)).comp (LinearMap.proj i)
  have hEval (Y : ∀ i,K i) (z : E) (j : H) :
      probe z j Y= paperSupport1405 K Y (C j) z := by
    simp [probe,paperSupport1405,Fintype.linearCombination_apply,
      LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply]
  have hpoly (z : E) (j : H) : ∃ q : ℂ[X],
      (∀t,q.eval t=paperSupport1405 K (curve t) (C j) z) ∧
      q.coeff 1=paperSupport1405 K X (C j) z := by
    obtain ⟨q,hq,hq1⟩ := hProbe (probe z j)
    refine ⟨q,?_,?_⟩
    · intro t
      rw [hq,hEval]
    · rw [hq1,hEval]
  choose V hV hV1 using hpoly
  have hV0 (z j) : (V z j).eval 0=paperSupport1405 K F (C j) z := by
    rw [hV,h0]
  let V' : Matrix E H ℂ[X] := V
  let d := (V'.submatrix e _root_.id).det
  have hd0 : d.eval 0=1 := by
    change (Polynomial.evalRingHom 0) (V'.submatrix e _root_.id).det=1
    rw [(Polynomial.evalRingHom (0:ℂ)).map_det]
    have h : (V'.submatrix e _root_.id).map (Polynomial.evalRingHom 0) = (1 : Matrix H H ℂ) := by
      rw [←hPivot]
      ext i j
      exact hV0 (e i) j
    change ((V'.submatrix e _root_.id).map (Polynomial.evalRingHom 0)).det=1
    rw [h,Matrix.det_one]
  have hd : d≠0 := by
    intro h
    rw [h,Polynomial.eval_zero] at hd0
    exact zero_ne_one hd0
  obtain ⟨U,hU,hUmax⟩ := paper_linear_pencil_rank_open1405
    (paperGammaMap1405 K Γ) (paperGammaMap1405 K Δ) hRank
  let T := U\{t | Polynomial.IsRoot d t}
  have hT : T.Infinite := hU.sdiff (Polynomial.finite_setOfPred_isRoot hd)
  refine ⟨V',T,hT,hV0,hV1,?_⟩
  intro t ht
  have hmax := hUmax t ht.1
  have hΓ : finrank ℂ (LinearMap.range (paperGammaMap1405 K (Γ+t • Δ))) =
      finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ)) := by
    rw [paperGammaMap_pencil1405]
    exact hmax
  have hF' : paperGammaMap1405 K (Γ+t • Δ) (curve t)=0 := by
    rw [paperGammaMap_pencil1405]
    exact hcurve t
  have hdet : ((V'.map (Polynomial.evalRingHom t)).submatrix e _root_.id).det≠0 := by
    have hne : d.eval t≠0 := ht.2
    exact ((Polynomial.evalRingHom t).map_det (V'.submatrix e _root_.id)) ▸ hne
  have hr := Matrix.rank_submatrix_le (V'.map (Polynomial.evalRingHom t)) e _root_.id
  rw [Matrix.rank_of_det_ne_zero hdet] at hr
  have hr' := Matrix.rank_le_card_width (V'.map (Polynomial.evalRingHom t))
  have hRV : (V'.map (Polynomial.evalRingHom t)).rank=Fintype.card H := le_antisymm hr' hr
  have hle : LinearMap.range (V'.map (Polynomial.evalRingHom t)).mulVecLin ≤
      LinearMap.range (paperSupport1405 K (curve t)) := by
    rw [Matrix.range_mulVecLin,Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    refine ⟨C j,?_⟩
    funext z
    exact (hV z j t).symm
  have hSmax := hSupportMax (Γ+t • Δ) (curve t) hΓ hF'
  have hdV : finrank ℂ (LinearMap.range (V'.map (Polynomial.evalRingHom t)).mulVecLin)
        =finrank ℂ P := hRV.trans hp.symm
  have heq := Submodule.eq_of_le_of_finrank_eq hle
    (le_antisymm (Submodule.finrank_mono hle) (hSmax.trans_eq hdV.symm))
  exact ⟨Γ+t • Δ,curve t,hΓ,hF',hRV,heq⟩

#print axioms paper_gamma_support_curve1520
end
end RectangularH3.PaperPencil
