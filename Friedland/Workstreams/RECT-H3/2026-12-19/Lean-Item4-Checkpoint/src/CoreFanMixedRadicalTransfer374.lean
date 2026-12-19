import CoreFanMixedHessian374
import CoreFanMixedRawArc373
import CoreFanMixedActualArc372

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial RectangularH3.Projective.MotionLift
noncomputable section

set_option maxHeartbeats 1500000 in
/-- Extend the literal mixed radical to every singular member of Z along
the exact fixed-pair enlarged support arc. This step does not assume a
fresh radical or an independently chosen generic point. -/
theorem mixed_outer_radical_transfer374 {a b c r : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (s : I ⊕ J ≃ Fiber293 a b c) (i : Fin r)
    (g : MvPolynomial (Arm293 a b c r ⊕ J) ℂ) (hCommon : mixedCommonOnGram374 s i g)
    (m : Mark293 a b c r) (T : Matrix (Fin a × Fin b) (Fin c) ℂ)
    (hR : ∀ y : Arm293 a b c r → ℂ,
      ((literalJacPoly294 a b c r).map (eval y)).rank≤Fintype.card I)
    (hSat : stationaryRadials368 m ⊔ stationaryContactSum368 m T =
      stationaryRadials368 m ⊔ stationaryTangencySum368 m T)
    (hFull : T.rank=c) (hf : literalJac293 m *ᵥ (fun p => T p.1 p.2)=0)
    (hs : 2≤finrank ℂ (LinearMap.ker (fixedPairMatrix364 m i*T).mulVecLin))
    (G : Fin a × Fin b → ℂ) (hGi : fixedPairMatrix364 m i *ᵥ G=0)
    (hG : dotProductEquiv ℂ (Fin a × Fin b) G ∈ mixedOuterFlag370 m T) :
    let y := literalMarkPack294 m
    let D := eval (Sum.elim y (fun _ : J => 0)) (fanRawPolyDen307 s)
    let x₀ := Sum.elim y (fun j => D⁻¹*T (s (.inr j)).1 (s (.inr j)).2)
    D≠0 → eval x₀ g≠0 →
    ∀ η : PairArm300 a b → ℂ, mixedActualRadical374 m T i η →
    ∀ v ∈ LinearMap.ker (literalBorderFirst365 m T i),
      (mixedHess374 G *ᵥ η) ⬝ᵥ v=0 := by
  dsimp only
  intro hD hg η hη v hv
  obtain ⟨u,l,w,e,he,_,_,hQ,h0,hFix,hArc⟩ :=
    mixed_outer_actual_arc372 m T hSat hFull hf i hs G hGi hG
  let U := fun (t : ℂ) => T+t • mixedRankOne369 G l
  let mt (t : ℂ) : Mark293 a b c r :=
    ⟨m.x,m.y,fun j => mixedThirdMark369 l (w j) (m.z j) t⟩
  obtain ⟨x,e',he',hx0,hx⟩ := mixed_exact_gram_arc373 s m T G l w e he g hR
    (fun t ht => (hArc t ht).2.1) (fun t ht => (hArc t ht).2.2.2) hD hg
  have hReg (t : ℂ) (ht : e'.eval t≠0) :
      (mixedHess374 (U t *ᵥ u) *ᵥ η) ⬝ᵥ v=0 := by
    obtain ⟨hat,hgt,_,hMap,hWord⟩ := hx t ht
    have hQsame : fixedPairMatrix364 (mt t) i=fixedPairMatrix364 m i :=
      mixed_pair_fix_of_xy381 m (mt t) rfl rfl i
    have hX : literalPairMatrix362 (mt t) i=literalPairMatrix362 m i := by
      have hh := congrArg Matrix.transpose hQsame
      simpa only [fixedPairMatrix364,literalPairMatrix362,Matrix.transpose_transpose] using hh
    have hKer :
        LinearMap.ker (literalBorderFirst365 (mt t) (U t) i)=
          LinearMap.ker (literalBorderFirst365 m T i) := by
      calc
        _ = LinearMap.ker (literalBorderFirst365 m (U t) i) := by
          unfold literalBorderFirst365
          rw [hX]
        _ = _ := mixed_contact_input_same372 m T (U t) i ((hArc t hat).2.2.1 i)
    have hH : literalHessMatrix362 (mt t) (U t) i=literalHessMatrix362 m T i := by
      rw [mixed_hess_literal374,mixed_hess_literal374,show (mt t).z i=m.z i from (hFix t).1,
        show U t *ᵥ m.z i=T *ᵥ m.z i from (hFix t).2.1]
    have hs : (fixedPairMatrix364 (mt t) i*U t) *ᵥ u=0 := by
      rw [hQsame]; exact (hFix t).2.2.2
    have hη' : mixedActualRadical374 (mt t) (U t) i η := by
      unfold mixedActualRadical374
      rw [hKer,hH]
      exact hη
    exact hCommon (mt t) (U t) (x t) hgt hMap hWord u hs η hη' v (hKer.symm ▸ hv)
  have hm : (mixedHess374 (T *ᵥ u) *ᵥ η) ⬝ᵥ v=0 := by
    simpa [U] using hReg 0 he'
  obtain ⟨t,ht⟩ : ∃ t : ℂ, (e'*Polynomial.X).eval t≠0 := by
    by_contra! hh
    have hz : e'*Polynomial.X=0 := by
      apply Polynomial.funext
      intro t
      rw [Polynomial.eval_zero,hh t]
    exact mul_ne_zero (fun hz => he' (by rw [hz,Polynomial.eval_zero])) Polynomial.X_ne_zero hz
  rw [Polynomial.eval_mul,Polynomial.eval_X,mul_ne_zero_iff] at ht
  have ht' := hReg t ht.1
  rw [show U t *ᵥ u=T *ᵥ u+t • G from (hFix t).2.2.1,
    mixed_hess_add374,mixed_hess_smul374,Matrix.add_mulVec,Matrix.smul_mulVec,
    add_dotProduct,smul_dotProduct,hm,zero_add] at ht'
  exact (smul_eq_zero.mp ht').resolve_left ht.2

#print axioms mixed_outer_radical_transfer374
end
end RectangularH3.FortyEight.SmallWide
