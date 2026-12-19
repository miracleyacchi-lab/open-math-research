import CoreFanFullMarkedUpperAligned494
import CoreFanActualOldRankOnUpperSeed480

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial RectangularH3.Contact
open RectangularH3.Projective.MotionLift
noncomputable section
/-- Instantiate the full-support comparison with the actual marked
old/enlarged pair kernels and actual quotient contact images. No
external choice of the labelled subspaces or their lifts is needed. -/
theorem full_marked_rank_charge_aligned495 {a b c r : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (s : I ⊕ J ≃ Fiber293 a b c)
    (hR : ∀ u : Arm293 a b c r → ℂ,
      ((literalJacPoly294 a b c r).map (eval u)).rank ≤ Fintype.card I)
    (hSeed : ∃ u : Arm293 a b c r → ℂ,
      Function.Injective (((literalJacPoly294 a b c r).map (eval u)).submatrix _root_.id
        (s ∘ Sum.inl)).mulVec) :
    ∃ d, ∃ F : Matrix (Fin d) (Fin a × Fin b) (MvPolynomial (Arm293 a b c r ⊕ J) ℂ),
      ∃ g : MvPolynomial (Arm293 a b c r ⊕ J) ℂ, g≠0 ∧
      ∀ (m : Mark293 a b c r) (T : Matrix (Fin a × Fin b) (Fin c) ℂ),
        T.rank=c →
        (∀ n : Mark293 a b c r, (literalJac293 n).rank≤(literalJac293 m).rank) →
        literalJac293 m *ᵥ (fun p => T p.1 p.2)=0 →
        (∀ i, 2≤finrank ℂ (ker (fixedPairMatrix364 m i*T).mulVecLin)) →
        let x₀ := upperRawPoint447 s m T
        eval x₀ g≠0 →
        eval (Sum.elim (literalMarkPack294 m) (fun _ : J => 0)) (fanRawPolyDen307 s)≠0 →
        (LinearIndependent ℂ (literalRadial302 (literalMarkPack294 m))) →
        (∀ i, rawRadialSpan313 (literalMarkPack294 m) ⊓
          range (literalPairMatrix362 m i).mulVecLin =
          Submodule.span ℂ {literalRadial302 (literalMarkPack294 m) i}) →
        let S := extendedContact308 Sum.inl (fanRawWord307 s) x₀
        let Z := ker (F.map (eval x₀)).mulVecLin
        let R := rawRadialSpan313 (literalMarkPack294 m)
        let B := actualContactPlane449 m T S R
        Z = actualCoefficient460 Sum.inl (fanRawWord307 s) x₀ ∅ ∧
        finrank ℂ (labelledContactTensor403 (outerPairPlane449 m Z) B) +
          T.rank*finrank ℂ (S.map R.mkQ) + r*(a+b+c) ≤
          (∑ i, finrank ℂ (B i)) + 2*r + (literalJac293 m).rank +
            finrank ℂ Z*finrank ℂ (S.map R.mkQ) := by
  obtain ⟨d,F,g,hg,hUpper⟩ := full_marked_contact_upper_aligned494 s hR hSeed
  refine ⟨d,F,g,hg,?_⟩
  intro m T hp hm hf hs
  dsimp only
  intro hG hD hInd hRad
  obtain ⟨hAlign,hU⟩ := hUpper m T hp hm hf hs hG hD
  refine ⟨hAlign,?_⟩
  have hOld := actual_old_rank_on_upper_seed480 s hR m T hp hm hf hD hInd hRad
  dsimp only at hU hOld
  omega

#print axioms full_marked_rank_charge_aligned495
end
end RectangularH3.FortyEight.SmallWide
