import CoreFanSameGramMotionCharge558
import CoreFanGenericFullMotionCharge556
import CoreFanNonfullCoefficientAlign536
import CoreFanSameGramRadialMotion564
import CoreFanMotionJointRank306

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial RectangularH3.Contact RectangularH3.Projective.MotionLift
noncomputable section

set_option maxHeartbeats 650000 in
theorem generic_same_gram_motion_charge_with_width_guard_scratch {a b c r : ℕ} {H I J : Type}
    [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I] [Fintype J]
    (ρ : H ⊕ Fin c ≃ Fin r) (η : I ⊕ J ≃ Fiber293 a b c)
    (ha : 0<a) (hb : 0<b) (hr : 0<r) (hc : L a b+2≤c)
    (hDefect : ¬ ComplexSpan a b c r)
    (hD : fanRawPolyDen307 (r:=r) η≠0)
    (hR : ∀ u : Arm293 a b c r → ℂ, ((literalJacPoly294 a b c r).map (eval u)).rank≤Fintype.card I)
    (hSeed : ∃ u : Arm293 a b c r → ℂ,
      Function.Injective (((literalJacPoly294 a b c r).map (eval u)).submatrix
        _root_.id (η ∘ Sum.inl)).mulVec) :
    ∃ w g : ℕ, Generic (fun x : Arm293 a b c r ⊕ J → ℂ =>
      let f := fanRawWord307 (r:=r) η
      let m := literalMarkOf294 (x ∘ Sum.inl)
      let T := slices293 (fun p => eval x (f p))
      let x₀ := upperRawPoint447 η m T
      let Z := (extendedContact308 Sum.inl f x₀).dualAnnihilator
      let A := (extendedStack308 Sum.inl f).map (eval x₀)
      let X := stackContact302.map (eval (literalMarkPack294 m))
      let W := (rawRadialSpan313 (literalMarkPack294 m)).dualAnnihilator
      let N := Z.comap W.subtype
      let j := N.mapQ Z W.subtype le_rfl
      let G := normalizedSeedGale341 (literalThird343 ρ m)
      let D := fun i => Fin (finrank ℂ (seedPairSpace343 m (ρ i)))
      let B : (i : H ⊕ Fin c) → D i → Fin a × Fin b → ℂ :=
        fun i j => (Module.finBasis ℂ (seedPairSpace343 m (ρ i)) j).val
      x₀=x ∧ finrank ℂ Z=w+g ∧
      (∃ ω : MvPolynomial (Arm293 a b c r ⊕ J) ℂ, eval x ω≠0 ∧
        ∀ y, eval y ω≠0 →
          let R := rawRadialSpan313 (y ∘ Sum.inl)
          let S := extendedContact308 Sum.inl f y
          let C₀ := actualCoefficient460 Sum.inl f y
          finrank ℂ (C₀ ∅)=w+g ∧
          ∀ i : Fin r, finrank ℂ (range ((S.map R.mkQ).mkQ.comp
            ((rawPairTangent313 (y ∘ Sum.inl) i).map R.mkQ).subtype))=w) ∧
      literalJac293 m *ᵥ (fun p => T p.1 p.2)=0 ∧
      (∀ n : Mark293 a b c r, (literalJac293 n).rank≤(literalJac293 m).rank) ∧
      IsUnit ((literalThird343 ρ m).submatrix _root_.id Sum.inr).det ∧
      eval (Sum.elim (literalMarkPack294 m) (fun _ : J => 0)) (fanRawPolyDen307 η)≠0 ∧
      (∀ y : Arm293 a b c r ⊕ J → ℂ,
        ((extendedStack308 Sum.inl f).map (eval y)).rank≤A.rank ∧
        (((extendedStack308 Sum.inl f).map (eval y)).rank=A.rank →
          finrank ℂ (extendedContact308 Sum.inl f y)≤finrank ℂ (extendedContact308 Sum.inl f x₀))) ∧
      ∃ seed : Matrix ((i : H ⊕ Fin c) × D i) Unit ℂ,
        pairValues B seed=T*literalThird343 ρ m ∧
        let U := WordVelocity133 B G seed
        let dA := (actualBorderDerivative550 B Sum.inr ρ.symm ((literalThird343 ρ m).submatrix _root_.id Sum.inr)
          (literalPairMatrix362 m)).comp (wordColumnLinear552.comp U.subtype)
        ∃ (Q : Z →ₗ[ℂ] Module.Dual ℂ (Fin r × Row302 a b c → ℂ))
          (dZ : U →ₗ[ℂ] (Z →ₗ[ℂ] (Module.Dual ℂ (Fin a × Fin b → ℂ) ⧸ Z))),
          (∀ z v, Q z (A *ᵥ v)=z.val (X *ᵥ v)) ∧
          (∀ u z (z' : Module.Dual ℂ (Fin a × Fin b → ℂ)),
            (∀ v ∈ ker A.mulVecLin, z' (X *ᵥ v)=Q z (dA u *ᵥ v)) → dZ u z=Z.mkQ z') ∧
          ∃ d' : U →ₗ[ℂ] (Z →ₗ[ℂ] W ⧸ N),
            (∀ u z, j (d' u z)=dZ u z) ∧ 1+r*w≤finrank ℂ (range d')+c*(w+g)) := by
  classical
  let A := Arm293 a b c r
  let f := fanRawWord307 (r:=r) η
  let p₀ : Fin a := ⟨0,ha⟩
  let q₀ : Fin b := ⟨0,hb⟩
  let i₀ : Fin r := ⟨0,hr⟩
  obtain ⟨w,g,ω,hω,hωGate⟩ := actual_physical_width_branch510 η hD hr
  have hWidthKeep : Generic (fun y : A ⊕ J → ℂ => eval y ω≠0 ∧
      let R := rawRadialSpan313 (y ∘ Sum.inl)
      let S := extendedContact308 Sum.inl f y
      let T := rawPairTangent313 (y ∘ Sum.inl)
      let Z := actualCoefficient460 Sum.inl f y
      finrank ℂ (Z (originalMarkedPrefix488 r 0))=w+g ∧
      finrank ℂ (Z (originalMarkedPrefix488 r 1))=g ∧
      ∀ i, finrank ℂ (range ((S.map R.mkQ).mkQ.comp ((T i).map R.mkQ).subtype))=w) :=
    ⟨ω,hω,fun y hy => ⟨hy,hωGate y hy⟩⟩
  let Xp := (stackContact302 (a:=a) (b:=b) (c:=c) (r:=r)).map
    (rename (Sum.inl : A → A ⊕ J))
  have hXp (y : A ⊕ J → ℂ) : Xp.map (eval y)=stackContact302.map (eval (y ∘ Sum.inl)) := by
    ext i j
    simp [Xp,eval_rename]
  obtain ⟨n,d,hBmax,hPmax,hBopen⟩ :=
    fan_border_and_projected_rank_open306 (extendedStack308 Sum.inl f) Xp
  have hPiv := fan_literal_third_pivot342 (a:=a) (b:=b) (J:=J) ρ
  have hG := (hWidthKeep.and hBopen).and ((fan_raw_word_den_open307 η hSeed).and hPiv)
  have hG' := (folded_gram_projection_width515 η hR hSeed).and
    (fan_nonzero_pair_open313 (Sum.inl : A → A ⊕ J) p₀ q₀)
  have hDef := fan_defect_slice_max_open315 hDefect η hR hSeed
  refine ⟨w,g, ((hG.and hG').and hDef).mono ?_⟩
  intro x ⟨⟨⟨⟨⟨hωx,hWidth'⟩,hBo⟩,hDen,hPivot⟩,hIm,hMarks⟩,hKer,hMaxJac,hMaxSupp⟩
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
  have hRankLe : T.rank≤c := by simpa using Matrix.rank_le_card_width T
  have hNonfull (hn : T.rank<c) : C₀ ∅=range T.mulVecLin := by
    rw [eval_literalJac294] at hKer
    exact nonfull_coefficient_align536 Sum.inl f x
      (fan_actual_nonfull_contact340 Sum.inl f x hKer hMaxJac hMaxSupp hn)
  have htr : T.rank=c ∨ T.rank=w+g := by
    by_cases hFull : T.rank=c
    · exact Or.inl hFull
    · right
      rw [hNonfull (lt_of_le_of_ne hRankLe hFull)] at hZ₀
      exact hZ₀
  have hNull (i : Fin r) := actual_old_rank_physical_bound517 Sum.inl f x i
    ⟨p₀,(hMarks i).1⟩ ⟨q₀,(hMarks i).2⟩ hJ hc
  have hwc : w≤c := by
    have hi := (hWidth'.2.2 i₀).symm.le.trans (hNull i₀).1
    omega
  have hw : w≤T.rank := by rcases htr with h | h <;> omega
  have hν : 0<a*b*c-(literalJac293 m).rank := by
    obtain ⟨m',_,hp,_,_,hm',_⟩ := literal_max_defect293 hDefect
    have hn := (literalJac293 m').mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card] at hn
    change (literalJac293 m').rank + _ = _ at hn
    rw [show Fintype.card (Fiber293 a b c)=a*b*c by simp [Fiber293]] at hn
    have hh := hm' m
    omega
  have hFib (i : H ⊕ Fin c) :
      let bas := Module.finBasis ℂ (seedPairSpace343 m (ρ i))
      finrank ℂ ((range T.mulVecLin).comap ((Matrix.of fun v j => (bas j).val v).mulVecLin))=T.rank-w := by
    have hF := literal_support_fibre_width552 m T (ρ i) hJ
    by_cases hFull : T.rank=c
    · have hSel := literal_support_singleton_fibre553 Sum.inl f x (ρ i) w g hJ hFull hZ₀
        (hZi (ρ i)) (hIm (fun i => (hNull i).2) (ρ i))
      exact (hF.1.trans hF.2.symm).trans (hFull.symm ▸ hSel)
    · have hMap := folded_width_dimension529 Sum.inl f x (ρ i)
      dsimp only at hMap
      rw [show actualCoefficient460 Sum.inl f x ∅=range T.mulVecLin from
        hNonfull (lt_of_le_of_ne hRankLe hFull), hWidth'.2.2 (ρ i)] at hMap
      dsimp only
      rw [hF.1,hMap]
      exact congrArg (fun n : ℕ => n - w) (show finrank ℂ (range T.mulVecLin)=T.rank from rfl)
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
    rw [hX,hBo.1]
    exact hBmax y
  have hRanks (y : A ⊕ J → ℂ) :
      ((extendedStack308 Sum.inl f).map (eval y)).rank≤
        ((extendedStack308 Sum.inl f).map (eval (upperRawPoint447 η m T))).rank ∧
      (((extendedStack308 Sum.inl f).map (eval y)).rank=
        ((extendedStack308 Sum.inl f).map (eval (upperRawPoint447 η m T))).rank →
        finrank ℂ (extendedContact308 Sum.inl f y)≤
          finrank ℂ (extendedContact308 Sum.inl f (upperRawPoint447 η m T))) := by
    refine ⟨hMax y,fun hy => ?_⟩
    rw [hX,hBo.1] at hy
    have hh := hPmax y hy
    rw [hXp,extended_stack_contact_image549] at hh
    have hdim := hBo.2
    rw [hXp,extended_stack_contact_image549] at hdim
    rw [hX,hdim]
    exact hh
  have hZ' : finrank ℂ (extendedContact308 Sum.inl f (upperRawPoint447 η m T)).dualAnnihilator=w+g :=
    hX.symm ▸ hZ
  have hSplit : T.rank=c ∨ T.rank=finrank ℂ
      (extendedContact308 Sum.inl f (upperRawPoint447 η m T)).dualAnnihilator := by
    rw [hZ']
    exact htr
  obtain ⟨seed,hSeed',Q,dZ,hQ,hWhole,hBudget⟩ :=
    same_gram_motion_charge558 ρ η m T hJ hm hR hDen' hPivot hMaxSupp hSplit hw hν hFib hMax
  obtain ⟨d',hj,hrank⟩ :=
    same_gram_radial_motion564 ρ η m T hJ hm hPivot hR hDen' hRanks seed hSeed' Q dZ hQ hWhole
  refine ⟨hX,hZ',⟨ω,hωx,?_⟩,hJ,hm,hPivot,hDen',hRanks,seed,hSeed',Q,dZ,hQ,hWhole,d',hj,?_⟩
  · intro y hy
    have hG := hωGate y hy
    dsimp only at hG ⊢
    rw [show originalMarkedPrefix488 r 0=∅ by simp [originalMarkedPrefix488]] at hG
    exact ⟨hG.1,hG.2.2⟩
  · rwa [hZ',← hrank] at hBudget

#print axioms generic_same_gram_motion_charge_with_width_guard_scratch
end
end RectangularH3.FortyEight.SmallWide
