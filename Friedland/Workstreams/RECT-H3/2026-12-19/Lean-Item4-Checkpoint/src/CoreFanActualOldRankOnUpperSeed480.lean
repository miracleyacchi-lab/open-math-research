import CoreFanActualFullMarkedRank479

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial RectangularH3.Contact
open RectangularH3.Projective.MotionLift
noncomputable section

/-- Exact old tensor rank on the very same rational Gram seed as the
full-support contact upper inequality. -/
theorem actual_old_rank_on_upper_seed480 {a b c r : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (s : I ⊕ J ≃ Fiber293 a b c)
    (hR : ∀ u : Arm293 a b c r → ℂ,
      ((literalJacPoly294 a b c r).map (eval u)).rank ≤ Fintype.card I)
    (m : Mark293 a b c r) (T : Matrix (Fin a × Fin b) (Fin c) ℂ)
    (hT : T.rank=c)
    (hm : ∀ n : Mark293 a b c r, (literalJac293 n).rank≤(literalJac293 m).rank)
    (hf : literalJac293 m *ᵥ (fun p => T p.1 p.2)=0)
    (hD : eval (Sum.elim (literalMarkPack294 m) (fun _ : J => 0)) (fanRawPolyDen307 s)≠0)
    (hInd : LinearIndependent ℂ (literalRadial302 (literalMarkPack294 m)))
    (hRad : ∀ i, rawRadialSpan313 (literalMarkPack294 m) ⊓
        range (literalPairMatrix362 m i).mulVecLin =
      Submodule.span ℂ {literalRadial302 (literalMarkPack294 m) i}) :
    let x₀ := upperRawPoint447 s m T
    let S := extendedContact308 Sum.inl (fanRawWord307 s) x₀
    let R := rawRadialSpan313 (literalMarkPack294 m)
    let B := actualContactPlane449 m T S R
    finrank ℂ (labelledContactTensor403
      (fun i => Submodule.span ℂ {T.mulVecLin.rangeRestrict (m.z i)}) B) +
      r*(a+b+c) = (∑ i, finrank ℂ (B i)) + 2*r + (literalJac293 m).rank := by
  dsimp only
  let x₀ := upperRawPoint447 s m T
  let S := extendedContact308 Sum.inl (fanRawWord307 s) x₀
  have hWord : (fun i => eval x₀ (fanRawWord307 s i)) = fun i => T i.1 i.2 := by
    have hj : ((literalJacPoly294 a b c r).map (eval (literalMarkPack294 m))) *ᵥ
        (fun i => T i.1 i.2)=0 := by rw [eval_literalJac294,literalMarkOf_pack294]; exact hf
    exact (exact_gram_free363 s (literalMarkPack294 m) _ (hR _) hj hD).2
  have hS0 : S=stationaryRadials368 m ⊔ stationaryContactSum368 m T := by
    change extendedContact308 Sum.inl (fanRawWord307 s) x₀=_
    rw [actual_contact_stationary370,show literalMarkOf294 (x₀ ∘ Sum.inl)=m from literalMarkOf_pack294 m,hWord]
    rfl
  have hSC (i : Fin r) : contactImageLabel449 m T i≤S := by
    rw [hS0]
    exact ((le_iSup (fun j => contactImageLabel449 m T j) i)).trans le_sup_right
  exact original_full_marked_contact_rank479 m T S hT hf hm hSC hInd hRad

#print axioms actual_old_rank_on_upper_seed480
end
end RectangularH3.FortyEight.SmallWide
