import CoreFanSameGramFullMotionCharge552
import CoreFanMotionActualSingletonFibre553
import CoreFanPhysicalWidthBranch510
import CoreFanOldRankPhysicalBound517
import CoreFanFoldedGramWidth515
import CoreFanActualScalarDimensions513

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial RectangularH3.Contact RectangularH3.Projective.MotionLift
noncomputable section

set_option maxHeartbeats 650000 in
theorem generic_full_motion_charge556 {a b c r : ℕ} {H I J : Type}
    [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I] [Fintype J]
    (ρ : H ⊕ Fin c ≃ Fin r) (η : I ⊕ J ≃ Fiber293 a b c)
    (ha : 0<a) (hb : 0<b) (hr : 0<r) (hc : L a b+2≤c)
    (hD : fanRawPolyDen307 (r:=r) η≠0)
    (hR : ∀ u : Arm293 a b c r → ℂ, ((literalJacPoly294 a b c r).map (eval u)).rank≤Fintype.card I)
    (hSeed : ∃ u : Arm293 a b c r → ℂ,
      Function.Injective (((literalJacPoly294 a b c r).map (eval u)).submatrix
        _root_.id (η ∘ Sum.inl)).mulVec) :
    ∃ w g : ℕ, Generic (fun x : Arm293 a b c r ⊕ J → ℂ =>
      let f := fanRawWord307 (r:=r) η
      let m := literalMarkOf294 (x ∘ Sum.inl)
      let T := slices293 (fun p => eval x (f p))
      let Z := (extendedContact308 Sum.inl f x).dualAnnihilator
      let G := normalizedSeedGale341 (literalThird343 ρ m)
      let D := fun i => Fin (finrank ℂ (seedPairSpace343 m (ρ i)))
      let B : (i : H ⊕ Fin c) → D i → Fin a × Fin b → ℂ :=
        fun i j => (Module.finBasis ℂ (seedPairSpace343 m (ρ i)) j).val
      finrank ℂ Z=w+g ∧
      (T.rank=c → 0<a*b*c-(literalJac293 m).rank →
        ∃ seed : Matrix ((i : H ⊕ Fin c) × D i) Unit ℂ,
          pairValues B seed=T*literalThird343 ρ m ∧
          ∃ dZ : WordVelocity133 B G seed →ₗ[ℂ] (Z →ₗ[ℂ] (Module.Dual ℂ (Fin a × Fin b → ℂ) ⧸ Z)),
            1+r*w≤finrank ℂ (range dZ)+c*(w+g))) := by
  classical
  let A := Arm293 a b c r
  let f := fanRawWord307 (r:=r) η
  let p₀ : Fin a := ⟨0,ha⟩
  let q₀ : Fin b := ⟨0,hb⟩
  let i₀ : Fin r := ⟨0,hr⟩
  obtain ⟨w,g,hWidth⟩ := actual_physical_width_branch510 η hD hr
  obtain ⟨n,hBmax,hBopen⟩ := fan_global_rank_open306 (extendedStack308 Sum.inl f)
  have hPiv := fan_literal_third_pivot342 (a:=a) (b:=b) (J:=J) ρ
  have hG := (hWidth.and hBopen).and ((fan_raw_word_den_open307 η hSeed).and hPiv)
  have hG' := (folded_gram_projection_width515 η hR hSeed).and
    (fan_nonzero_pair_open313 (Sum.inl : A → A ⊕ J) p₀ q₀)
  refine ⟨w,g, (hG.and hG').mono ?_⟩
  intro x ⟨⟨⟨hWidth',hBo⟩,hDen,hPivot⟩,hIm,hMarks⟩
  dsimp only
  let u := x ∘ Sum.inl
  let m := literalMarkOf294 u
  let T := slices293 (fun p => eval x (f p))
  let S := extendedContact308 Sum.inl f x
  let Z := S.dualAnnihilator
  let C₀ := actualCoefficient460 Sum.inl f x
  obtain ⟨hm,hJ⟩ := good_gram_basic510 η hR x hDen
  have hZ₀ : finrank ℂ (C₀ ∅)=w+g := by
    have h := hWidth'.1
    change finrank ℂ (C₀ (originalMarkedPrefix488 r 0))=w+g at h
    rw [show originalMarkedPrefix488 r 0=∅ by simp [originalMarkedPrefix488]] at h
    exact h
  have hZi (i : Fin r) : finrank ℂ (C₀ {i})=g := by
    have hh := actual_coefficient_physical_width509 Sum.inl f x i
    have hw := hWidth'.2.2 i
    dsimp only at hh
    rw [hw] at hh
    change finrank ℂ (C₀ {i})+w=finrank ℂ (C₀ ∅) at hh
    omega
  have hZ : finrank ℂ Z=w+g := by
    let D := dotProductEquiv ℂ (Fin a × Fin b)
    have hEq : C₀ ∅=Z.comap D.toLinearMap := by
      ext z
      simp only [C₀,actualCoefficient460,Submodule.mem_inf,Submodule.mem_iInf]
      exact ⟨And.left,fun h => ⟨h,fun i => (Finset.notMem_empty _ i.property).elim⟩⟩
    rw [hEq,contact_dual_comap_dim513] at hZ₀
    exact hZ₀
  refine ⟨hZ,fun hFull hν => ?_⟩
  have hNull (i : Fin r) := actual_old_rank_physical_bound517 Sum.inl f x i
    ⟨p₀,(hMarks i).1⟩ ⟨q₀,(hMarks i).2⟩ hJ hc
  have hw : w≤c := by
    have hi := (hWidth'.2.2 i₀).symm.le.trans (hNull i₀).1
    omega
  have hFib (i : H ⊕ Fin c) :
      let bas := Module.finBasis ℂ (seedPairSpace343 m (ρ i))
      finrank ℂ ((range T.mulVecLin).comap ((Matrix.of fun v j => (bas j).val v).mulVecLin))=c-w := by
    have hc := literal_support_fibre_width552 m T (ρ i) hJ
    have hSel := literal_support_singleton_fibre553 Sum.inl f x (ρ i) w g hJ hFull hZ₀
      (hZi (ρ i)) (hIm (fun i => (hNull i).2) (ρ i))
    exact (hc.1.trans hc.2.symm).trans hSel
  have hPack : literalMarkPack294 m=u := by
    funext ⟨i,k⟩
    rcases k with k | (k|k) <;> rfl
  have hDen' : eval (Sum.elim (literalMarkPack294 m) (fun _ : J => 0)) (fanRawPolyDen307 η)≠0 := by
    rw [hPack,fan_raw_poly_eval_den307,fan_raw_poly_eval_pivot307]
    rw [fan_raw_poly_eval_den307,fan_raw_poly_eval_pivot307] at hDen
    exact hDen
  have hX : upperRawPoint447 η m T=x := upper_raw_replay499 η x hDen
  have hMax (y : A ⊕ J → ℂ) :
      ((extendedStack308 Sum.inl f).map (eval y)).rank≤
        ((extendedStack308 Sum.inl f).map (eval (upperRawPoint447 η m T))).rank := by
    rw [hX,hBo]
    exact hBmax y
  obtain ⟨seed,hSeed',_,dZ,_,_,hBudget⟩ :=
    same_gram_full_motion_charge552 ρ η m T hJ hm hR hDen' hPivot hFull hw hν hFib hMax
  have hh : ∃ d : _ →ₗ[ℂ] (((extendedContact308 Sum.inl f (upperRawPoint447 η m T)).dualAnnihilator) →ₗ[ℂ]
      (Module.Dual ℂ (Fin a × Fin b → ℂ) ⧸ (extendedContact308 Sum.inl f (upperRawPoint447 η m T)).dualAnnihilator)),
      1+r*w≤finrank ℂ (range d)+c*finrank ℂ (extendedContact308 Sum.inl f (upperRawPoint447 η m T)).dualAnnihilator :=
    ⟨dZ,hBudget⟩
  rw [hX,show finrank ℂ (extendedContact308 Sum.inl f x).dualAnnihilator=w+g from hZ] at hh
  exact ⟨seed,hSeed',hh⟩

#print axioms generic_full_motion_charge556
end
end RectangularH3.FortyEight.SmallWide
