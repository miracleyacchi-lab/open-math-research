import CoreFanMotionWordScale536
import CoreFanMotionLift286
import Mathlib.Analysis.Calculus.Deriv.Polynomial

namespace RectangularH3.Projective.MotionLift
open Matrix LinearMap Polynomial
noncomputable section

theorem canonical_quotient_section_jet592 {I J V Y : Type*}
    [Fintype I] [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
    [AddCommGroup Y] [Module ℂ Y]
    (F : Matrix I J ℂ[X]) (X : Matrix V J ℂ) (N : Matrix V Unit ℂ[X])
    (e : ℂ[X]) (he : e.eval 0≠0)
    (hF : ∀ t, e.eval t≠0 → (atParam F t).rank≤(atParam F 0).rank)
    (hN : ∀ t, e.eval t≠0 → dotProductEquiv ℂ V ((atParam N t).col ()) ∈
      ((ker (atParam F t).mulVecLin).map X.mulVecLin).dualAnnihilator)
    (M : (V → ℂ) →ₗ[ℂ] Y) (hM : Function.Surjective M)
    (hRad : ∀ t, e.eval t≠0 → ker M ≤ (ker (atParam F t).mulVecLin).map X.mulVecLin)
    (s : ℂ) (dF : Matrix I J ℂ) (dN : Matrix V Unit ℂ)
    (hF1 : pCoeff 1 F=s • atParam F 0+dF)
    (hN1 : pCoeff 1 N=s • atParam N 0+dN)
    (l : Module.Dual ℂ (I → ℂ))
    (hl : ∀ v, l (atParam F 0 *ᵥ v)=
      dotProductEquiv ℂ V ((atParam N 0).col ()) (X *ᵥ v)) :
    ∃ (L : ℂ → Module.Dual ℂ Y) (dL : Module.Dual ℂ Y),
      (∀ y, HasDerivAt (fun t => L t y) (dL y) 0) ∧
      (∀ t, e.eval t≠0 → ∀ v, L t (M v)=
        (1-s*t) * dotProductEquiv ℂ V ((atParam N t).col ()) v) ∧
      ∀ v ∈ ker (atParam F 0).mulVecLin, dL (M (X *ᵥ v))=l (dF *ᵥ v) := by
  classical
  obtain ⟨S,hS⟩ := M.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hM)
  obtain ⟨P,hP0,hP1,hP⟩ := motion_word_scale536 N (atParam N 0) dN 0 s rfl hN1
  have hP1' : pCoeff 1 P=dN := by simpa using hP1
  let L (t : ℂ) : Module.Dual ℂ Y := (dotProductEquiv ℂ V ((atParam P t).col ())).comp S
  let dL : Module.Dual ℂ Y := (dotProductEquiv ℂ V (dN.col ())).comp S
  have hNorm (t : ℂ) (v : V → ℂ) :
      dotProductEquiv ℂ V ((atParam P t).col ()) v =
        (1-s*t)* dotProductEquiv ℂ V ((atParam N t).col ()) v := by
    rw [hP]
    change dotProductEquiv ℂ V ((1+(0-s)*t) • (atParam N t).col ()) v = _
    simp [sub_eq_add_neg]
  have hKill (t : ℂ) (ht : e.eval t≠0) (v : V → ℂ) (hv : v∈ker M) :
      dotProductEquiv ℂ V ((atParam P t).col ()) v=0 := by
    rw [hNorm,(Submodule.mem_dualAnnihilator _).mp (hN t ht) v (hRad t ht hv),mul_zero]
  have hL (t : ℂ) (ht : e.eval t≠0) (v : V → ℂ) :
      L t (M v)=dotProductEquiv ℂ V ((atParam P t).col ()) v := by
    have hm : S (M v)-v∈ker M := by
      apply mem_ker.mpr
      rw [map_sub,show M (S (M v))=M v from LinearMap.congr_fun hS _,sub_self]
    have h := hKill t ht _ hm
    rw [map_sub,sub_eq_zero] at h
    exact h
  let poly (v : V → ℂ) : ℂ[X] := ∑ i, C (v i)*P i ()
  have hGe (v : V → ℂ) (t : ℂ) :
      (poly v).eval t=dotProductEquiv ℂ V ((atParam P t).col ()) v := by
    change (∑ i, C (v i)*P i ()).eval t = ∑ i, (P i ()).eval t*v i
    simp [Polynomial.eval_finsetSum,mul_comm]
  have hGc (v : V → ℂ) :
      (poly v).coeff 1=dotProductEquiv ℂ V (dN.col ()) v := by
    have hc (i : V) : (P i ()).coeff 1=dN i () := congrFun (congrFun hP1' i) ()
    change (∑ i, C (v i)*P i ()).coeff 1 = ∑ i, dN i ()*v i
    simp [Polynomial.finsetSum_coeff,hc,mul_comm]
  have hDL (v : V → ℂ) (hv : v∈ker M) :
      dotProductEquiv ℂ V (dN.col ()) v=0 := by
    have he' : e≠0 := by intro hz; simp [hz] at he
    have hg : poly v=0 := by
      apply (mul_eq_zero.mp ?_).resolve_right he'
      apply Polynomial.funext
      intro t
      rw [eval_mul,eval_zero]
      by_cases ht : e.eval t=0
      · rw [ht,mul_zero]
      · rw [hGe,hKill t ht v hv,zero_mul]
    rw [← hGc,hg,Polynomial.coeff_zero]
  refine ⟨L,dL,?_,fun t ht v => (hL t ht v).trans (hNorm t v),?_⟩
  · intro y
    have hf : (fun t => L t y) = fun t => (poly (S y)).eval t :=
      funext fun t => (hGe (S y) t).symm
    rw [hf]
    have hh := (poly (S y)).hasDerivAt (0:ℂ)
    have hder : (poly (S y)).derivative.eval 0 = dL y := by
      rw [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_derivative]
      simpa [dL] using hGc (S y)
    rwa [hder] at hh
  · intro v hv
    have hm : S (M (X *ᵥ v))-(X *ᵥ v)∈ker M := by
      apply mem_ker.mpr
      rw [map_sub,show M (S (M (X *ᵥ v)))=M (X *ᵥ v) from LinearMap.congr_fun hS _,sub_self]
    have h := hDL _ hm
    rw [map_sub,sub_eq_zero] at h
    exact h.trans (actual_border_arc_kernel_first143 F X N e he hF hN s dF dN hF1 hN1 l hl v hv)

#print axioms canonical_quotient_section_jet592
end
end RectangularH3.Projective.MotionLift
