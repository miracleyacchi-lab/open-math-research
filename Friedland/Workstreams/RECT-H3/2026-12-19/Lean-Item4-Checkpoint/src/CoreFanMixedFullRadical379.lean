import CoreFanMixedRadicalTransfer374
import CoreFanMixedCommonGeneric378

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial Module LinearMap
noncomputable section

set_option maxHeartbeats 1700000 in
/-- The enlarged mixed radical in the full-support case, on a single raw
Gram principal open. The saturation, original common radical, and
enlarged perturbation are all proved on the same actual family. -/
theorem mixed_enlarged_radical_full379 {a b c r : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (s : I ⊕ J ≃ Fiber293 a b c)
    (hR : ∀ u : Arm293 a b c r → ℂ,
      ((literalJacPoly294 a b c r).map (eval u)).rank≤Fintype.card I)
    (hSeed : ∃ u : Arm293 a b c r → ℂ,
      Function.Injective (((literalJacPoly294 a b c r).map (eval u)).submatrix _root_.id
        (s ∘ Sum.inl)).mulVec) :
    ∃ g : MvPolynomial (Arm293 a b c r ⊕ J) ℂ, g≠0 ∧
      ∀ (m : Mark293 a b c r) (T : Matrix (Fin a × Fin b) (Fin c) ℂ),
        T.rank=c →
        (∀ n : Mark293 a b c r, (literalJac293 n).rank≤(literalJac293 m).rank) →
        literalJac293 m *ᵥ (fun p => T p.1 p.2)=0 →
        (∀ i, 2≤finrank ℂ (LinearMap.ker (fixedPairMatrix364 m i*T).mulVecLin)) →
        let y := literalMarkPack294 m
        let D := eval (Sum.elim y (fun _ : J => 0)) (fanRawPolyDen307 s)
        let x := Sum.elim y (fun j => D⁻¹*T (s (.inr j)).1 (s (.inr j)).2)
        D≠0 → eval x g≠0 →
        ∀ (i : Fin r) (G : Fin a × Fin b → ℂ),
          fixedPairMatrix364 m i *ᵥ G=0 →
          dotProductEquiv ℂ (Fin a × Fin b) G ∈ mixedOuterFlag370 m T →
          ∀ η : PairArm300 a b → ℂ, mixedActualRadical374 m T i η →
          ∀ v ∈ LinearMap.ker (literalBorderFirst365 m T i),
            (mixedHess374 G *ᵥ η) ⬝ᵥ v=0 := by
  classical
  obtain ⟨p,hp,hSat⟩ := literal_full_support_saturation368 s
  choose q hq hCommon using fun i : Fin r => mixed_common_radical_generic378 s i hR hSeed
  let g := ∏ j, p j*q j
  have hg : g≠0 := Finset.prod_ne_zero_iff.mpr (fun j _ => mul_ne_zero (hp j) (hq j))
  refine ⟨g,hg,fun m T hFull hMax hf hs => ?_⟩
  dsimp only
  intro hD hG i G hGi hFlag η hη v hv
  let y := literalMarkPack294 m
  let D := eval (Sum.elim y (fun _ : J => 0)) (fanRawPolyDen307 s)
  let x := Sum.elim y (fun j => D⁻¹*T (s (.inr j)).1 (s (.inr j)).2)
  change eval x g≠0 at hG
  have hPair (j : Fin r) : eval x (p j)≠0 ∧ eval x (q j)≠0 := by
    have hprod : (∏ j, eval x (p j*q j))≠0 := by simpa only [g,map_prod] using hG
    have hj := Finset.prod_ne_zero_iff.mp hprod j (Finset.mem_univ _)
    rwa [map_mul,mul_ne_zero_iff] at hj
  have hS := hSat m T hR hMax hf hs hD (fun j => (hPair j).1)
  exact mixed_outer_radical_transfer374 s i (q i) (hCommon i) m T hR hS hFull hf (hs i)
    G hGi hFlag hD (hPair i).2 η hη v hv

#print axioms mixed_enlarged_radical_full379
end
end RectangularH3.FortyEight.SmallWide
