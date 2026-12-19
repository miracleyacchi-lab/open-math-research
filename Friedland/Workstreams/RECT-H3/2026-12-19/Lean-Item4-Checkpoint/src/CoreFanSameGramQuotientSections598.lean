import CoreFanActualFlagSections593
import CoreFanSameGramFullMotionCharge552
import CoreFanActualFlagWidth320

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial Polynomial RectangularH3.Projective.MotionLift
noncomputable section

private theorem literal_basis_word_injective598 {V I : Type*} [Fintype I]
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
/-- Construct the vertical physical quotient section from the same lifted
original word on the original Gram chart, with the canonical residual. -/
theorem same_gram_physical_quotient_sections598 {a b c r : ℕ} {H I J Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I] [Fintype J]
    (ρ : H ⊕ Fin c ≃ Fin r) (η : I ⊕ J ≃ Fiber293 a b c)
    (m : Mark293 a b c r) (C : Matrix (Fin a × Fin b) (Fin c) ℂ)
    (h : literalJac293 m *ᵥ (fun q => C q.1 q.2)=0)
    (hMax : ∀ n : Mark293 a b c r, (literalJac293 n).rank≤(literalJac293 m).rank)
    (hS : IsUnit ((literalThird343 ρ m).submatrix _root_.id Sum.inr).det)
    (hR : ∀ u : Arm293 a b c r → ℂ,
      ((literalJacPoly294 a b c r).map (eval u)).rank ≤ Fintype.card I)
    (hD : eval (Sum.elim (literalMarkPack294 m) (fun _ : J => 0)) (fanRawPolyDen307 η)≠0)
    (M : (Fin a × Fin b → ℂ) →ₗ[ℂ] Y) (hM : Function.Surjective M)
    (hMR : ker M=rawRadialSpan313 (literalMarkPack294 m))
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
    let Γ := normalizedSeedGale341 (literalThird343 ρ m)
    ∀ seed : Matrix ((i : H ⊕ Fin c) × D i) Unit ℂ, pairValues B seed=C*literalThird343 ρ m →
    let U := WordVelocity133 B Γ seed
    let dA := (actualBorderDerivative550 B Sum.inr ρ.symm ((literalThird343 ρ m).submatrix _root_.id Sum.inr)
      (literalPairMatrix362 m)).comp (wordColumnLinear552.comp U.subtype)
    ∀ (Q : Z →ₗ[ℂ] Module.Dual ℂ (Fin r × Row302 a b c → ℂ)),
      (∀ z v, Q z (A *ᵥ v)=z.val (X *ᵥ v)) →
      ∀ (u : U) (z : Z), ∃ (x : ℂ → (Arm293 a b c r ⊕ J → ℂ))
        (L : ℂ → Module.Dual ℂ Y) (dL : Module.Dual ℂ Y) (guard : ℂ[X]),
        x 0=x₀ ∧ guard.eval 0≠0 ∧
        (∀ v, L 0 (M v)=z.val v) ∧
        (∀ y, HasDerivAt (fun t => L t y) (dL y) 0) ∧
        (∀ t, guard.eval t≠0 → M.dualMap (L t)∈(extendedContact308 Sum.inl f (x t)).dualAnnihilator) ∧
        ∀ v ∈ ker A.mulVecLin, dL (M (X *ᵥ v))=Q z (dA u *ᵥ v) := by
  classical
  dsimp only
  let K := fun i => seedPairSpace343 m (ρ i)
  let B := fun i j => (Module.finBasis ℂ (K i) j).val
  let f := fanRawWord307 (r:=r) η
  let x₀ := upperRawPoint447 η m C
  let A₀ := (extendedStack308 Sum.inl f).map (eval x₀)
  let X := (stackContact302 (a:=a) (b:=b) (c:=c) (r:=r)).map (eval (literalMarkPack294 m))
  let Z := (extendedContact308 Sum.inl f x₀).dualAnnihilator
  obtain ⟨seed,hs,hArc⟩ := same_gram_word_arc549 ρ η m C h hMax hS hR hD
  intro seed' hs' Q hQ u z
  have he : seed'=seed := literal_basis_word_injective598 K (hs'.trans hs.symm)
  subst seed'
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
  have hRad (t : ℂ) (ht : guard.eval t≠0) :
      ker M≤(ker (atParam F t).mulVecLin).map X.mulVecLin := by
    rw [hk t ht,hMR]
    obtain ⟨_,_,hX',hY',_,_,_⟩ := hPath t ht
    have hr : rawRadialSpan313 (literalMarkPack294 m)=rawRadialSpan313 (x t ∘ Sum.inl) := by
      have hr' : literalRadial302 (literalMarkPack294 m)=literalRadial302 (x t ∘ Sum.inl) := by
        funext i ⟨p,q⟩
        change literalMarkPack294 m (i,.inl p) * literalMarkPack294 m (i,.inr (.inl q)) =
          (x t ∘ Sum.inl) (i,.inl p) * (x t ∘ Sum.inl) (i,.inr (.inl q))
        rw [hX',hY']
      exact congrArg (fun h : Fin r → Fin a × Fin b → ℂ => Submodule.span ℂ (Set.range h)) hr'
    rw [hr]
    exact fan_actual_contact_contains_radial320 Sum.inl f (x t)
  let dz := actualBorderDerivative550 B Sum.inr ρ.symm
    ((literalThird343 ρ m).submatrix _root_.id Sum.inr) (literalPairMatrix362 m) g
  let zz : ((ker (atParam F 0).mulVecLin).map X.mulVecLin).dualAnnihilator :=
    ⟨z.val, by rw [hF,hK₀]; exact z.property⟩
  obtain ⟨L,dL,e,he,hE,hL,hD,hActual,hJet⟩ :=
    actual_flag_quotient_jet593 F X guard hg hFmax hSmax M hM hRad
      (den.coeff 1) dz (by rw [hF]; exact hF₁) zz (Q z)
      (fun v => by change (Q z) (atParam F 0 *ᵥ v)=z.val (X *ᵥ v); rw [hF]; exact hQ z v)
  refine ⟨x,L,dL,e,hx,he,hL,hD,fun t ht => ?_,?_⟩
  · have hh := hActual t ht
    rw [hk t (hE t ht)] at hh
    exact hh
  · intro v hv
    change dL (M (X *ᵥ v))=Q z (dz *ᵥ v)
    apply hJet v
    rwa [hF]

#print axioms same_gram_physical_quotient_sections598
end
end RectangularH3.FortyEight.SmallWide
