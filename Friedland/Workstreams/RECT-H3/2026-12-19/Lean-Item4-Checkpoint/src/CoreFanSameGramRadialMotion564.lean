import CoreFanActualFlagRepresentative563
import CoreFanOriginalRadialLift562
import CoreFanRadialQuotientMotionRank563

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial Polynomial RectangularH3.Projective.MotionLift
noncomputable section

private theorem literal_basis_word_injective564 {V I : Type*} [Fintype I]
    [Fintype V] (K : I → Submodule ℂ (V → ℂ)) :
    Function.Injective (pairValues (fun i j => (Module.finBasis ℂ (K i) j).val)) := by
  classical
  intro f g h
  apply Matrix.ext
  rintro ⟨i,j⟩ ⟨⟩
  let b := Module.finBasis ℂ (K i)
  have he : b.equivFun.symm (fun j => f ⟨i,j⟩ ()) =
      b.equivFun.symm (fun j => g ⟨i,j⟩ ()) := by
    apply Subtype.ext
    funext v
    have hh := congrFun (congrFun h v) i
    simp only [Basis.equivFun_symm_apply,Submodule.coe_sum,Finset.sum_apply,
      Submodule.coe_smul,Pi.smul_apply,smul_eq_mul]
    change (∑ j, (b j).val v * f ⟨i,j⟩ ()) = ∑ j, (b j).val v * g ⟨i,j⟩ () at hh
    simpa only [mul_comm] using hh
  exact congrFun (b.equivFun.symm.injective he) j

set_option maxHeartbeats 1100000 in
/-- The original fixed-pair word computes an actual derivative representative
at each vector of the whole flag, and the radial quotient preserves rank. -/
theorem same_gram_radial_motion564 {a b c r : ℕ} {H I J : Type*}
    [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I] [Fintype J]
    (ρ : H ⊕ Fin c ≃ Fin r) (η : I ⊕ J ≃ Fiber293 a b c)
    (m : Mark293 a b c r) (C : Matrix (Fin a × Fin b) (Fin c) ℂ)
    (h : literalJac293 m *ᵥ (fun q => C q.1 q.2)=0)
    (hMax : ∀ n : Mark293 a b c r, (literalJac293 n).rank≤(literalJac293 m).rank)
    (hS : IsUnit ((literalThird343 ρ m).submatrix _root_.id Sum.inr).det)
    (hR : ∀ u : Arm293 a b c r → ℂ,
      ((literalJacPoly294 a b c r).map (eval u)).rank ≤ Fintype.card I)
    (hD : eval (Sum.elim (literalMarkPack294 m) (fun _ : J => 0)) (fanRawPolyDen307 η)≠0)
    (hRanks :
      let f := fanRawWord307 (r:=r) η
      let x₀ := upperRawPoint447 η m C
      let A := extendedStack308 Sum.inl f
      ∀ x : Arm293 a b c r ⊕ J → ℂ, (A.map (eval x)).rank≤(A.map (eval x₀)).rank ∧
        ((A.map (eval x)).rank=(A.map (eval x₀)).rank →
          finrank ℂ (extendedContact308 Sum.inl f x)≤finrank ℂ (extendedContact308 Sum.inl f x₀))) :
    let D := fun i => Fin (finrank ℂ (seedPairSpace343 m (ρ i)))
    let B : (i : H ⊕ Fin c) → D i → Fin a × Fin b → ℂ :=
      fun i j => (Module.finBasis ℂ (seedPairSpace343 m (ρ i)) j).val
    let f := fanRawWord307 (r:=r) η
    let x₀ := upperRawPoint447 η m C
    let A := (extendedStack308 Sum.inl f).map (eval x₀)
    let X := stackContact302.map (eval (literalMarkPack294 m))
    let Z := (extendedContact308 Sum.inl f x₀).dualAnnihilator
    let W := (rawRadialSpan313 (literalMarkPack294 m)).dualAnnihilator
    let Γ := normalizedSeedGale341 (literalThird343 ρ m)
    ∀ seed : Matrix ((i : H ⊕ Fin c) × D i) Unit ℂ, pairValues B seed=C*literalThird343 ρ m →
    let U := WordVelocity133 B Γ seed
    let dA := (actualBorderDerivative550 B Sum.inr ρ.symm ((literalThird343 ρ m).submatrix _root_.id Sum.inr)
      (literalPairMatrix362 m)).comp (wordColumnLinear552.comp U.subtype)
    ∀ (Q : Z →ₗ[ℂ] Module.Dual ℂ (Fin r × Row302 a b c → ℂ))
      (dZ : U →ₗ[ℂ] (Z →ₗ[ℂ] (Module.Dual ℂ (Fin a × Fin b → ℂ) ⧸ Z))),
      (∀ z v, Q z (A *ᵥ v)=z.val (X *ᵥ v)) →
      (∀ u z (z' : Module.Dual ℂ (Fin a × Fin b → ℂ)),
        (∀ v ∈ ker A.mulVecLin, z' (X *ᵥ v)=Q z (dA u *ᵥ v)) → dZ u z=Z.mkQ z') →
      let N := Z.comap W.subtype
      let j := N.mapQ Z W.subtype le_rfl
      ∃ d' : U →ₗ[ℂ] (Z →ₗ[ℂ] W ⧸ N),
        (∀ u z, j (d' u z)=dZ u z) ∧ finrank ℂ (range d')=finrank ℂ (range dZ) := by
  classical
  dsimp only
  let K := fun i => seedPairSpace343 m (ρ i)
  let B := fun i j => (Module.finBasis ℂ (K i) j).val
  let f := fanRawWord307 (r:=r) η
  let x₀ := upperRawPoint447 η m C
  let A₀ := (extendedStack308 Sum.inl f).map (eval x₀)
  let X := (stackContact302 (a:=a) (b:=b) (c:=c) (r:=r)).map (eval (literalMarkPack294 m))
  let Z := (extendedContact308 Sum.inl f x₀).dualAnnihilator
  let W := (rawRadialSpan313 (literalMarkPack294 m)).dualAnnihilator
  obtain ⟨seed,hs,hArc⟩ := same_gram_word_arc549 ρ η m C h hMax hS hR hD
  intro seed' hs' Q dZ hQ hWhole
  have he : seed'=seed := literal_basis_word_injective564 K (hs'.trans hs.symm)
  subst seed'
  apply radial_quotient_motion_rank563 Z W dZ
  intro u z
  let g := asColumn133 u.val
  obtain ⟨F,_,den,guard,x,hg,_,hx,hF,_,hF₁,_,hPath⟩ := hArc g u.property
  have hk (t : ℂ) (ht : guard.eval t≠0) :
      (ker (atParam F t).mulVecLin).map X.mulVecLin=extendedContact308 Sum.inl f (x t) := by
    obtain ⟨_,hd,hx',hy',_,hBt,_⟩ := hPath t ht
    have heq : ker (atParam F t).mulVecLin =
        ker ((extendedStack308 Sum.inl f).map (eval (x t))).mulVecLin := by
      ext v
      simp only [mem_ker,Matrix.mulVecLin_apply,hBt,Matrix.smul_mulVec,smul_eq_zero,hd,false_or]
      rfl
    change Submodule.map (stackContact302.map (eval (literalMarkPack294 m))).mulVecLin (ker (atParam F t).mulVecLin) = _
    rw [heq,frozen_contact_image549 _ _ hx' hy',extended_stack_contact_image549]
  have hK₀ : (ker A₀.mulVecLin).map X.mulVecLin=extendedContact308 Sum.inl f x₀ := by
    simpa only [hx,hF] using hk 0 hg
  have hFmax (t : ℂ) (ht : guard.eval t≠0) : (atParam F t).rank≤(atParam F 0).rank := by
    obtain ⟨_,hd,_,_,_,hBt,_⟩ := hPath t ht
    rw [hF,hBt,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hd)]
    exact (hRanks (x t)).1
  have hSmax (t : ℂ) (ht : guard.eval t≠0) (hr : (atParam F t).rank = (atParam F 0).rank) :
      finrank ℂ ((ker (atParam F t).mulVecLin).map X.mulVecLin)≤
        finrank ℂ ((ker (atParam F 0).mulVecLin).map X.mulVecLin) := by
    obtain ⟨_,hd,_,_,_,hBt,_⟩ := hPath t ht
    rw [hF,hBt,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hd)] at hr
    rw [hk t ht,hF,hK₀]
    exact (hRanks (x t)).2 hr
  have hu₀ : x₀ ∘ Sum.inl=literalMarkPack294 m := rfl
  let dz := actualBorderDerivative550 B Sum.inr ρ.symm
    ((literalThird343 ρ m).submatrix _root_.id Sum.inr) (literalPairMatrix362 m) g
  have hRep : ∃ z' : Module.Dual ℂ (Fin a × Fin b → ℂ),
      ∀ v ∈ ker A₀.mulVecLin, z' (X *ᵥ v)=Q z (dz *ᵥ v) := by
    let zz : ((ker (atParam F 0).mulVecLin).map X.mulVecLin).dualAnnihilator :=
      ⟨z.val, by rw [hF,hK₀]; exact z.property⟩
    simpa only [hF] using actual_flag_representative_rank_stratum563 F X guard hg hFmax hSmax
      (den.coeff 1) dz (by rw [hF]; exact hF₁) zz (Q z) (fun v => by change (Q z) (atParam F 0 *ᵥ v)=z.val (X *ᵥ v); rw [hF]; exact hQ z v)
  obtain ⟨z',hz'⟩ := hRep
  refine ⟨z',?_,hWhole u z z' hz'⟩
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro v hv
  have hRad := original_radial_lift562 Sum.inl f x₀ B Sum.inr ρ.symm
    ((literalThird343 ρ m).submatrix _root_.id Sum.inr) (literalPairMatrix362 m) g
  dsimp only at hRad
  rw [hu₀] at hRad
  obtain ⟨k,⟨hkA,hkD⟩,rfl⟩ := hRad hv
  change z' (X *ᵥ k)=0
  rw [hz' k hkA,show dz *ᵥ k=0 from mem_ker.mp hkD,map_zero]

#print axioms same_gram_radial_motion564
end
end RectangularH3.FortyEight.SmallWide
