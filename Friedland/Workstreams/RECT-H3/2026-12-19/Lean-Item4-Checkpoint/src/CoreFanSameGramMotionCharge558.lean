import CoreFanSameGramFullMotionCharge552
import CoreFanMaximalLiteralWordSupport559
import CoreFanSameGramDerivative550
import CoreFanFrozenContactWord549
import CoreFanMotionSupportCovectorRank550
import CoreFanMotionFullWordSupport551
import CoreFanRealizedWordChargeReadout554

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial Polynomial RectangularH3.Projective.MotionLift
noncomputable section

set_option maxHeartbeats 1000000 in
/-- The HIGHER vertical charge, on the same original Gram chart in either support branch.
Its only local rank input is the given uniform width of the lifted
intersection; both derivative maps are realized by the same arcs. -/
theorem same_gram_motion_charge558 {a b c r w : ℕ} {H I J : Type*}
    [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I] [Fintype J]
    (ρ : H ⊕ Fin c ≃ Fin r) (η : I ⊕ J ≃ Fiber293 a b c)
    (m : Mark293 a b c r) (C : Matrix (Fin a × Fin b) (Fin c) ℂ)
    (h : literalJac293 m *ᵥ (fun p => C p.1 p.2)=0)
    (hMax : ∀ n : Mark293 a b c r, (literalJac293 n).rank≤(literalJac293 m).rank)
    (hRank : ∀ u : Arm293 a b c r → ℂ, ((literalJacPoly294 a b c r).map (eval u)).rank≤Fintype.card I)
    (hD : eval (Sum.elim (literalMarkPack294 m) (fun _ : J => 0)) (fanRawPolyDen307 η)≠0)
    (hS : IsUnit ((literalThird343 ρ m).submatrix _root_.id Sum.inr).det)
    (hSuppMax : ∀ (n : Mark293 a b c r) (v : Fiber293 a b c → ℂ),
      (literalJac293 n).rank=(literalJac293 m).rank →
      literalJac293 n *ᵥ v=0 → (slices293 v).rank≤C.rank)
    (hBranch : C.rank=c ∨ C.rank=finrank ℂ
      (extendedContact308 Sum.inl (fanRawWord307 (r:=r) η) (upperRawPoint447 η m C)).dualAnnihilator)
    (hw : w≤C.rank) (hν : 0<a*b*c-(literalJac293 m).rank)
    (hFib : let D := fun i => Fin (finrank ℂ (seedPairSpace343 m (ρ i)))
      let B : (i : H ⊕ Fin c) → D i → Fin a × Fin b → ℂ :=
        fun i j => (Module.finBasis ℂ (seedPairSpace343 m (ρ i)) j).val
      ∀ i, finrank ℂ ((range C.mulVecLin).comap (pairFrame133 B i))=C.rank-w)
    (hBmax : let f := fanRawWord307 (r:=r) η
      let A := extendedStack308 Sum.inl f
      ∀ x : Arm293 a b c r ⊕ J → ℂ,
        (A.map (eval x)).rank≤(A.map (eval (upperRawPoint447 η m C))).rank) :
    let f := fanRawWord307 (r:=r) η
    let x₀ := upperRawPoint447 η m C
    let Z := (extendedContact308 Sum.inl f x₀).dualAnnihilator
    let A := (extendedStack308 Sum.inl f).map (eval x₀)
    let X := stackContact302.map (eval (literalMarkPack294 m))
    let G := normalizedSeedGale341 (literalThird343 ρ m)
    let D := fun i => Fin (finrank ℂ (seedPairSpace343 m (ρ i)))
    let B : (i : H ⊕ Fin c) → D i → Fin a × Fin b → ℂ :=
      fun i j => (Module.finBasis ℂ (seedPairSpace343 m (ρ i)) j).val
    ∃ seed : Matrix ((i : H ⊕ Fin c) × D i) Unit ℂ,
      pairValues B seed=C*literalThird343 ρ m ∧
      let U := WordVelocity133 B G seed
      let dA := (actualBorderDerivative550 B Sum.inr ρ.symm ((literalThird343 ρ m).submatrix _root_.id Sum.inr)
        (literalPairMatrix362 m)).comp (wordColumnLinear552.comp U.subtype)
      ∃ (Q : Z →ₗ[ℂ] Module.Dual ℂ (Fin r × Row302 a b c → ℂ))
        (dZ : U →ₗ[ℂ] (Z →ₗ[ℂ] (Module.Dual ℂ (Fin a × Fin b → ℂ) ⧸ Z))),
        (∀ z v, Q z (A *ᵥ v)=z.val (X *ᵥ v)) ∧
        (∀ u z (z' : Module.Dual ℂ (Fin a × Fin b → ℂ)),
          (∀ v ∈ ker A.mulVecLin, z' (X *ᵥ v)=Q z (dA u *ᵥ v)) → dZ u z=Z.mkQ z') ∧
        1+r*w≤finrank ℂ (range dZ)+c*finrank ℂ Z := by
  classical
  dsimp only
  let Zt := literalThird343 ρ m
  let S := Zt.submatrix _root_.id Sum.inr
  let Γ := normalizedSeedGale341 Zt
  let Kp := fun i => seedPairSpace343 m (ρ i)
  let D := fun i => Fin (finrank ℂ (Kp i))
  let bas := fun i => Module.finBasis ℂ (Kp i)
  let B (i : H ⊕ Fin c) (j : D i) := (bas i j).val
  let u := literalMarkPack294 m
  let f := fanRawWord307 (r:=r) η
  let x₀ := upperRawPoint447 η m C
  let A₀ := (extendedStack308 Sum.inl f).map (eval x₀)
  let X := stackContact302.map (eval u)
  let Z := ((ker A₀.mulVecLin).map X.mulVecLin).dualAnnihilator
  let ν := a*b*c-(literalJac293 m).rank
  obtain ⟨seed,hs,hArc⟩ := same_gram_word_arc549 ρ η m C h hMax hS hRank hD
  let U := WordVelocity133 B Γ seed
  let W₀ := (pairValues B seed).submatrix _root_.id ρ.symm
  let P := (Support131 B seed).map (dotProductEquiv ℂ (Fin a × Fin b)).toLinearMap
  let dB : U →ₗ[ℂ] Matrix (Fin r × Row302 a b c) (Frame302 a b c r) ℂ :=
    (actualBorderDerivative550 B Sum.inr ρ.symm S (literalPairMatrix362 m)).comp
      (wordColumnLinear552.comp U.subtype)
  have hZt : Zt.rank=c := by
    have hl := (rank_of_det_ne_zero (isUnit_iff_ne_zero.mp hS)).ge.trans
      (Matrix.rank_submatrix_le Zt _root_.id Sum.inr)
    exact (by simpa using Matrix.rank_le_card_height Zt : Zt.rank≤c).antisymm (by simpa using hl)
  have hΓ : Γ.rank=Fintype.card H := (normalized_seed_gale341 Zt hS).2.1
  have hΓmax := literal_max_implies_gale_max351 ρ m hMax hS bas
  have hK : ker Zt.mulVecLin=galeRelation Γ := (normalized_seed_gale_relation346 Zt hS).symm
  have hZtop : range Zt.mulVecLin=⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    change Zt.rank=finrank ℂ (Fin c → ℂ)
    rw [hZt,Module.finrank_pi,Fintype.card_fin]
  have hSuppEq : Support131 B seed=range C.mulVecLin := by
    change range (pairValues B seed).mulVecLin=_
    rw [hs,Matrix.mulVecLin_mul,LinearMap.range_comp,hZtop,Submodule.map_top]
  obtain ⟨_,hSupp⟩ := maximal_literal_word_support559 ρ m C hSuppMax hS bas seed hs
  have hSeedJ : fixedPairGale B Γ*seed=0 := by
    apply Matrix.ext
    rintro ⟨i,p⟩ ⟨⟩
    rw [fixedPairGale_row]
    have hZ := (descended_seed_gale341 Zt C hS).1
    have hx := congrFun (congrFun hZ p) i
    rw [← hs] at hx
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,pairValues,Matrix.of_apply,Matrix.zero_apply,mul_comm] using hx
  have hνEq : finrank ℂ (ker (fixedPairGale B Γ).mulVecLin)=ν := by
    rw [fixed_gale_nullity_eq_literal350 ρ m Γ hZt hK bas]
    have hJ := (literalJac293 m).mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card] at hJ
    have hCard : Fintype.card (Fiber293 a b c)=a*b*c := by simp [Fiber293]
    rw [hCard] at hJ
    exact Nat.eq_sub_of_add_eq' hJ
  have hPdim : finrank ℂ (Support131 B seed)=C.rank := by
    rw [hSuppEq]
    rfl
  have hPd : finrank ℂ P=C.rank := by
    exact ((Submodule.equivMapOfInjective _ (dotProductEquiv ℂ (Fin a × Fin b)).injective
      (Support131 B seed)).finrank_eq.symm).trans hPdim
  have hFib' (i : H ⊕ Fin c) : finrank ℂ ((Support131 B seed).comap (pairFrame133 B i)) =
      finrank ℂ (Support131 B seed)-w := by rw [hPdim,hSuppEq]; exact hFib i
  have hCard : Fintype.card (H ⊕ Fin c)=r := by rw [Fintype.card_congr ρ,Fintype.card_fin]
  have hCardH : Fintype.card H ≤ Fintype.card (H ⊕ Fin c) := by simp
  have hCdim : Fintype.card (H ⊕ Fin c)-Fintype.card H=c := by simp
  obtain ⟨R₀,hR₀⟩ := (pairValues B seed).mulVecLin.rangeRestrict.exists_rightInverse_of_surjective
    (pairValues B seed).mulVecLin.range_rangeRestrict
  obtain ⟨hReadP,dP,hRankP,hRead⟩ := support_motion_covector_rank550 B Γ seed R₀ hR₀ hΓ hΓmax
    hSupp hSeedJ ρ.symm ν w c
    (hPdim.symm ▸ hw) hCardH hCdim hνEq hFib'
  rw [hCard] at hRankP
  have baseData : Z=(extendedContact308 Sum.inl f x₀).dualAnnihilator ∧ P≤Z := by
    have hz (j) : (fun p => (fixedPairGale B Γ * (0 : Matrix ((i : H ⊕ Fin c) × D i) Unit ℂ)) (j,p) ())
        ∈ Support131 B seed := by
      rw [Matrix.mul_zero]
      exact Submodule.zero_mem _
    obtain ⟨A,W,den,guard,x,hg,hd,hx,hA,hW,_,_,hData⟩ := hArc 0 hz
    obtain ⟨_,hdt,hx₁,hx₂,hK,hA',hW'⟩ := hData 0 hg
    rw [hW] at hW'
    change W₀ = den.eval 0 • _ at hW'
    change x 0=x₀ at hx
    have hMem := scaled_stack_contact_word549 Sum.inl f (x 0) u hx₁ hx₂ hK (atParam A 0)
      (den.eval 0) hdt hA'
    rw [hA] at hMem
    refine ⟨?_,?_⟩
    · rw [← hx]; exact hMem.1
    · intro v hv
      have hv' : v∈range ((dotProductEquiv ℂ (Fin a × Fin b)).toLinearMap.comp W₀.mulVecLin) :=
        hReadP.symm ▸ hv
      obtain ⟨z,rfl⟩ := hv' 
      have hz := hMem.2 z
      rw [← hW'] at hz
      exact hz
  have hSplit : finrank ℂ P=c ∨ finrank ℂ P=finrank ℂ Z := by
    rw [hPd,baseData.1]
    exact hBranch
  have hPaths (g : U) := hArc (asColumn133 g.val) g.property
  obtain ⟨Q,dZ,hQ,hWhole,_,hCharge⟩ := higher_charge_of_realized_word_readout554 A₀ X dB W₀ P hReadP baseData.2 dP
    (fun g => by
      obtain ⟨A,W,den,guard,x,hg,hd,hx,hA,hW,hA₁,hW₁,hData⟩ := hPaths g
      let v := (pairValues B (asColumn133 g.val)).submatrix _root_.id ρ.symm
      refine ⟨A,W,v,guard,den.coeff 1,hg,hA,?_,?_,hW,hW₁,hRead g,?_⟩
      · intro t ht
        obtain ⟨_,hdt,_,_,_,hB,_⟩ := hData t ht
        rw [hB,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hdt)]
        exact hBmax _
      · exact hA₁
      · intro t ht z
        obtain ⟨_,hdt,hu,hv,hK,hB,hWt⟩ := hData t ht
        rw [hWt]
        exact (scaled_stack_contact_word549 Sum.inl f (x t) u hu hv hK (atParam A t)
          (den.eval t) hdt hB).2 z)
    ν r w c hν hSplit hRankP
  change 1+r*w≤finrank ℂ (range dZ)+c*finrank ℂ Z at hCharge
  have hFinal : ∃ (Q : Z →ₗ[ℂ] Module.Dual ℂ (Fin r × Row302 a b c → ℂ))
      (d : U →ₗ[ℂ] (Z →ₗ[ℂ] (Module.Dual ℂ (Fin a × Fin b → ℂ) ⧸ Z))),
      (∀ z v, Q z (A₀ *ᵥ v)=z.val (X *ᵥ v)) ∧
      (∀ u z (z' : Module.Dual ℂ (Fin a × Fin b → ℂ)),
        (∀ v ∈ ker A₀.mulVecLin, z' (X *ᵥ v)=Q z (dB u *ᵥ v)) → d u z=Z.mkQ z') ∧
      1+r*w≤finrank ℂ (range d)+c*finrank ℂ Z := ⟨Q,dZ,hQ,hWhole,hCharge⟩
  rw [baseData.1] at hFinal
  exact ⟨seed,hs,hFinal⟩

#print axioms same_gram_motion_charge558
end
end RectangularH3.FortyEight.SmallWide
