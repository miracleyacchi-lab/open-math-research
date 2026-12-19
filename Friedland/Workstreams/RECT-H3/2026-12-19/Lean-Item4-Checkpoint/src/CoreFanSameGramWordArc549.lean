import CoreFanMotionPivotDerivative541
import CoreFanFrozenActualArc548
import CoreFanMotionRawExact354
import CoreFanUpperWordSections447

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial Polynomial RectangularH3.Projective.MotionLift
noncomputable section
variable {a b c r : ℕ}

theorem physical_pair_frozen549 (m : Mark293 a b c r)
    (R : Matrix (Fin c) (Fin r) ℂ[X]) (ε : ℂ[X]) (t : ℂ) (i : Fin r) :
    (pairPoly300 (c:=c) i).map (eval (literalMarkPack294 (physicalMarkCurve324 m R ε t))) =
      literalPairMatrix362 m i := by
  apply Matrix.ext
  rintro p (k|k) <;>
    simp [literalPairMatrix362,pairPoly300,physicalMarkCurve324,Matrix.map_apply] <;>
      split_ifs <;> simp [literalMarkPack294]

/-- A single polynomial border and support word come from the same
original fixed-pair motion, with a common scalar part in the first
coefficient. The raw Gram chart is recovered, not selected anew. -/
theorem same_gram_word_arc549 {H I J : Type*}
    [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I] [Fintype J]
    (ρ : H ⊕ Fin c ≃ Fin r) (η : I ⊕ J ≃ Fiber293 a b c)
    (m : Mark293 a b c r) (C : Matrix (Fin a × Fin b) (Fin c) ℂ)
    (h : literalJac293 m *ᵥ (fun q => C q.1 q.2)=0)
    (hMax : ∀ n : Mark293 a b c r, (literalJac293 n).rank≤(literalJac293 m).rank)
    (hS : IsUnit ((literalThird343 ρ m).submatrix _root_.id Sum.inr).det)
    (hR : ∀ u : Arm293 a b c r → ℂ,
      ((literalJacPoly294 a b c r).map (eval u)).rank ≤ Fintype.card I)
    (hD : eval (Sum.elim (literalMarkPack294 m) (fun _ : J => 0)) (fanRawPolyDen307 η)≠0) :
    let Z := literalThird343 ρ m
    let Γ := normalizedSeedGale341 Z
    let S := Z.submatrix _root_.id Sum.inr
    let D := fun i => Fin (finrank ℂ (seedPairSpace343 m (ρ i)))
    let B : (i : H ⊕ Fin c) → D i → Fin a × Fin b → ℂ :=
      fun i j => (Module.finBasis ℂ (seedPairSpace343 m (ρ i)) j).val
    let f := fanRawWord307 (r:=r) η
    let x₀ := upperRawPoint447 η m C
    let A₀ := (extendedStack308 Sum.inl f).map (eval x₀)
    ∃ seed : Matrix ((i : H ⊕ Fin c) × D i) Unit ℂ,
      pairValues B seed=C*Z ∧
      ∀ g : Matrix ((i : H ⊕ Fin c) × D i) Unit ℂ,
      (∀ j, (fun p => (fixedPairGale B Γ*g) (j,p) ())∈Support131 B seed) →
      let W₀ := (pairValues B seed).submatrix _root_.id ρ.symm
      let v := (pairValues B g).submatrix _root_.id ρ.symm
      let V := (pairValues B g).submatrix _root_.id Sum.inr*S⁻¹
      let A₁ := frozenWordStack542 (literalPairMatrix362 m) V v
      ∃ (A : Matrix (Fin r × Row302 a b c) (Frame302 a b c r) ℂ[X])
        (W : Matrix (Fin a × Fin b) (Fin r) ℂ[X])
        (den guard : ℂ[X]) (x : ℂ → (Arm293 a b c r ⊕ J → ℂ)),
      guard.eval 0≠0 ∧ den.eval 0=1 ∧ x 0=x₀ ∧
      atParam A 0=A₀ ∧ atParam W 0=W₀ ∧
      pCoeff 1 A=den.coeff 1 • A₀+A₁ ∧ pCoeff 1 W=den.coeff 1 • W₀+v ∧
      ∀ t, guard.eval t≠0 →
        let n := literalMarkOf294 (x t ∘ Sum.inl)
        let T := slices293 (fun p => eval (x t) (f p))
        eval (x t) (fanRawPolyDen307 η)≠0 ∧ den.eval t≠0 ∧
        (∀ i j, literalMarkPack294 m (i,.inl j) = (x t ∘ Sum.inl) (i,.inl j)) ∧
        (∀ i j, literalMarkPack294 m (i,.inr (.inl j)) = (x t ∘ Sum.inl) (i,.inr (.inl j))) ∧
        literalJac293 n *ᵥ (fun p => T p.1 p.2)=0 ∧
        atParam A t=(den.eval t) • (extendedStack308 Sum.inl f).map (eval (x t)) ∧
        atParam W t=(den.eval t) • (T*(Matrix.of n.z).transpose) := by
  classical
  dsimp only
  let Z := literalThird343 ρ m
  let S := Z.submatrix _root_.id Sum.inr
  let D := fun i => Fin (finrank ℂ (seedPairSpace343 m (ρ i)))
  let B : (i : H ⊕ Fin c) → D i → Fin a × Fin b → ℂ :=
    fun i j => (Module.finBasis ℂ (seedPairSpace343 m (ρ i)) j).val
  let f := fanRawWord307 (r:=r) η
  let x₀ := upperRawPoint447 η m C
  let A₀ := (extendedStack308 Sum.inl f).map (eval x₀)
  obtain ⟨seed,hs,hLift⟩ := literal_seed_realizes_pivot_derivative541 ρ m C h hMax hS
  refine ⟨seed,hs,fun g hg => ?_⟩
  obtain ⟨d,ε,q,R,T,N,hd,hε,hq,hm₀,hT₀,hN₀,hN₁,hT₁,hArc⟩ := hLift g hg
  let n (t : ℂ) := physicalMarkCurve324 m R ε t
  let u (t : ℂ) := literalMarkPack294 (n t)
  let fv (t : ℂ) (p : Fiber293 a b c) := (d.eval t)⁻¹ * (T p.1 p.2).eval t
  let Den (t : ℂ) := eval (Sum.elim (u t) (fun _ : J => 0)) (fanRawPolyDen307 η)
  let x (t : ℂ) := Sum.elim (u t) (fun j => (Den t)⁻¹*fv t (η (.inr j)))
  let W := (gaugeWordNumerator293 B N).submatrix _root_.id ρ.symm
  let A := frozenWordStack542 (fun i => (literalPairMatrix362 m i).map Polynomial.C) T W
  let V := (pairValues B g).submatrix _root_.id Sum.inr*S⁻¹
  have hFirst : pCoeff 1 T=d.coeff 1 • C+V := by
    change pCoeff 1 T-d.coeff 1 • C=V at hT₁
    exact ((sub_eq_iff_eq_add).mp hT₁).trans (add_comm _ _)
  have hDx : eval (Sum.elim (u 0) (fun _ : J => 0)) (fanRawPolyDen307 η)≠0 := by
    change n 0=m at hm₀
    unfold u
    rwa [hm₀]
  have hJ (t : ℂ) (ht : q.eval t≠0) : literalJac293 (n t) *ᵥ fv t=0 :=
    (hArc t ht).2.2.1
  obtain ⟨_,_,δ,hδ,_,hRaw⟩ := physical_motion_raw_exact354 η m R T d ε q
    (by rw [hd]; exact one_ne_zero) (by rw [hε]; exact one_ne_zero) hq hR hDx hJ
  let guard := δ*q
  have hg0 : guard.eval 0≠0 := by simp [guard,hδ,hq]
  have hX₀ : x 0=x₀ := by
    have hu : u 0=literalMarkPack294 m := congrArg literalMarkPack294 hm₀
    have hfv : fv 0 = fun p => C p.1 p.2 := by
      funext p
      change (d.eval 0)⁻¹ * (atParam T 0) p.1 p.2 = _
      rw [hd,hT₀,inv_one,one_mul]
    unfold x x₀ upperRawPoint447 Den
    rw [hu,hfv]
  have hArcAll (t : ℂ) (ht : guard.eval t≠0) :
      let n' := literalMarkOf294 (x t ∘ Sum.inl)
      let T' := slices293 (fun p => eval (x t) (f p))
      eval (x t) (fanRawPolyDen307 η)≠0 ∧ d.eval t≠0 ∧
      literalJac293 n' *ᵥ (fun p => T' p.1 p.2)=0 ∧
      (∀ i, (pairPoly300 (c:=c) i).map (eval (x t ∘ Sum.inl))=literalPairMatrix362 m i) ∧
      d.eval t • T'=atParam T t ∧
      d.eval t • (T'*(Matrix.of n'.z).transpose)=atParam W t := by
    change (δ*q).eval t≠0 at ht
    rw [Polynomial.eval_mul,mul_ne_zero_iff] at ht
    obtain ⟨hDen,_,hF⟩ := hRaw t ht.1
    obtain ⟨hdt,_,hk,hw⟩ := hArc t ht.2
    have hxleft : x t ∘ Sum.inl=u t := rfl
    have hn' : literalMarkOf294 (x t ∘ Sum.inl)=n t := by rw [hxleft]; exact literalMarkOf_pack294 _
    have ht' : slices293 (fun p => eval (x t) (f p))=(d.eval t)⁻¹ • atParam T t := by
      change (fun p => eval (x t) (f p))=fv t at hF
      rw [hF]
      rfl
    have hWP : atParam W t=(pairValues B (atParam N t)).submatrix _root_.id ρ.symm := by
      change (atParam (gaugeWordNumerator293 B N) t).submatrix _root_.id ρ.symm=_
      rw [gauge_word_at293]
    have hsc : pairValues B ((d.eval t)⁻¹ • atParam N t) =
        (d.eval t)⁻¹ • pairValues B (atParam N t) := by
      have hz : pairValues B (0 : Matrix ((i : H ⊕ Fin c) × D i) Unit ℂ)=0 := by
        apply Matrix.ext
        intro p i
        simp [pairValues]
      simpa only [add_zero,hz] using gauge_word_add_scale293 B (atParam N t) 0 (d.eval t)⁻¹
    have hJ' : literalJac293 (n t) *ᵥ (fun p =>
        (((d.eval t)⁻¹ • atParam T t) : Matrix (Fin a × Fin b) (Fin c) ℂ) p.1 p.2)=0 := hk
    refine ⟨hDen,hdt,?_,fun i => ?_,?_,?_⟩
    · rw [hn',ht']; exact hJ'
    · rw [hxleft]; exact physical_pair_frozen549 m R ε t i
    · rw [ht',smul_smul,mul_inv_cancel₀ hdt,one_smul]
    · rw [ht',hn',hw,hsc,hWP]
      change d.eval t • ((d.eval t)⁻¹ • (pairValues B (atParam N t)).submatrix _root_.id ρ.symm)=_
      rw [smul_smul,mul_inv_cancel₀ hdt,one_smul]
  have hAt (t : ℂ) (ht : guard.eval t≠0) :
      atParam A t=d.eval t • (extendedStack308 Sum.inl f).map (eval (x t)) := by
    apply frozen_actual_arc548 Sum.inl f x B ρ.symm (literalPairMatrix362 m) T N d guard _ t ht
    intro t ht
    obtain ⟨_,hdt,_,hP,hT,hW⟩ := hArcAll t ht
    refine ⟨hdt,hP,hT,hW.trans ?_⟩
    change (atParam (gaugeWordNumerator293 B N) t).submatrix _root_.id ρ.symm=_
    rw [gauge_word_at293]
  have hA₀ : atParam A 0=A₀ := by rw [hAt 0 hg0,hd,one_smul,hX₀]
  have hA₁ := frozen_border_first545 B ρ.symm (literalPairMatrix362 m) T N C V seed g
    (d.coeff 1) hT₀ hN₀ hFirst hN₁
  change atParam A 0=_ ∧ pCoeff 1 A=_ ∧ _ at hA₁
  have hB₁ : pCoeff 1 A=d.coeff 1 • A₀+
      frozenWordStack542 (literalPairMatrix362 m) V ((pairValues B g).submatrix _root_.id ρ.symm) := by
    rw [← hA₀,hA₁.1]
    exact hA₁.2.1
  have hW₀ : atParam W 0=(pairValues B seed).submatrix _root_.id ρ.symm := by
    change (atParam (gaugeWordNumerator293 B N) 0).submatrix _root_.id ρ.symm=_
    rw [gauge_word_at293,hN₀]
  have hW₁ : pCoeff 1 W = d.coeff 1 • (pairValues B seed).submatrix _root_.id ρ.symm+
      (pairValues B g).submatrix _root_.id ρ.symm := by
    change (pCoeff 1 (gaugeWordNumerator293 B N)).submatrix _root_.id ρ.symm=_
    rw [gauge_word_coeff293,hN₁,gauge_word_add_scale293]
    rfl
  exact ⟨A,W,d,guard,x,hg0,hd,hX₀,hA₀,hW₀,hB₁,hW₁,fun t ht => by
    obtain ⟨hDen,hdt,hK,_,_,hW⟩ := hArcAll t ht
    exact ⟨hDen,hdt,(fun _ _ => rfl),(fun _ _ => rfl),hK,hAt t ht,hW.symm⟩⟩

#print axioms physical_pair_frozen549
#print axioms same_gram_word_arc549
end
end RectangularH3.FortyEight.SmallWide
