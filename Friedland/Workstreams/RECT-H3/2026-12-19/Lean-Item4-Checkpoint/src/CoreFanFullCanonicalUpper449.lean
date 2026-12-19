import CoreFanFullActualUpper448
import CoreFanMixedLiteralKernel371

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial RectangularH3.Contact
open RectangularH3.Projective.MotionLift
noncomputable section

abbrev oldPairPlane449 {a b c r : ℕ} (m : Mark293 a b c r)
    (T : Matrix (Fin a × Fin b) (Fin c) ℂ) (i : Fin r) : Submodule ℂ (range T.mulVecLin) :=
  (ker (fixedPairMatrix364 m i).mulVecLin).comap (range T.mulVecLin).subtype

abbrev outerPairPlane449 {a b c r : ℕ} (m : Mark293 a b c r)
    (Z : Submodule ℂ (ActualPairForms417 a b)) (i : Fin r) : Submodule ℂ Z :=
  (ker (fixedPairMatrix364 m i).mulVecLin).comap Z.subtype

abbrev contactImageLabel449 {a b c r : ℕ} (m : Mark293 a b c r)
    (T : Matrix (Fin a × Fin b) (Fin c) ℂ) (i : Fin r) : Submodule ℂ (ActualPairForms417 a b) :=
  contactImage132 (literalBorderFirst365 m T i) (literalBorderHess365 m T i)
    (literalPairMatrix362 m i).mulVecLin

abbrev actualContactPlane449 {a b c r : ℕ} (m : Mark293 a b c r)
    (T : Matrix (Fin a × Fin b) (Fin c) ℂ) (S R : Submodule ℂ (ActualPairForms417 a b))
    (i : Fin r) : Submodule ℂ (S.map R.mkQ) :=
  ((contactImageLabel449 m T i).map R.mkQ).comap (S.map R.mkQ).subtype

/-- Instantiate the full-support comparison with the actual marked
old/enlarged pair kernels and actual quotient contact images. No
external choice of the labelled subspaces or their lifts is needed. -/
theorem full_canonical_contact_upper449 {a b c r : ℕ} {I J : Type*}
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
        let S := extendedContact308 Sum.inl (fanRawWord307 s) x₀
        let Z := ker (F.map (eval x₀)).mulVecLin
        let R := rawRadialSpan313 (literalMarkPack294 m)
        let B := actualContactPlane449 m T S R
        finrank ℂ (labelledContactTensor403 (outerPairPlane449 m Z) B)+T.rank*finrank ℂ (S.map R.mkQ) ≤
          finrank ℂ (labelledContactTensor403 (oldPairPlane449 m T) B)+finrank ℂ Z*finrank ℂ (S.map R.mkQ) := by
  classical
  obtain ⟨d,F,g,hg,hUp⟩ := full_actual_contact_upper448 s hR hSeed
  refine ⟨d,F,g,hg,?_⟩
  intro m T hp hm hf hs
  dsimp only
  intro hG hD
  let x₀ := upperRawPoint447 s m T
  let S := extendedContact308 Sum.inl (fanRawWord307 s) x₀
  let Z := ker (F.map (eval x₀)).mulVecLin
  let R := rawRadialSpan313 (literalMarkPack294 m)
  let B := actualContactPlane449 m T S R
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
  have hA (i : Fin r) : T.mulVecLin.rangeRestrict (m.z i)∈oldPairPlane449 m T i := by
    apply LinearMap.mem_ker.mpr
    have h := (mixed_literal_kernel_iff371 m T).mp hf |>.1 i
    change fixedPairMatrix364 m i *ᵥ (T *ᵥ m.z i)=0
    rwa [Matrix.mulVec_mulVec]
  have hB (i : Fin r) (y : ActualPairForms417 a b) (hy : y∈contactImageLabel449 m T i) :
      ∃ h : y∈S, (⟨R.mkQ y, Submodule.mem_map_of_mem h⟩ : S.map R.mkQ)∈B i :=
    ⟨hSC i hy, Submodule.mem_map_of_mem hy⟩
  have hC (i : Fin r) (z : outerPairPlane449 m Z i) : fixedPairMatrix364 m i *ᵥ z.val.val=0 :=
    LinearMap.mem_ker.mp z.property
  have hContact (i : Fin r) (y : B i) :
      ∃ (η : PairArm300 a b → ℂ) (hy : literalPairMatrix362 m i *ᵥ η∈S),
        mixedActualRadical374 m T i η ∧
        (⟨R.mkQ (literalPairMatrix362 m i *ᵥ η),Submodule.mem_map_of_mem hy⟩ : S.map R.mkQ)=y.val := by
    obtain ⟨w,hw,he⟩ := y.property
    have hwS := hSC i hw
    obtain ⟨⟨η,τ⟩,hη,hwη⟩ := hw
    have he' : literalPairMatrix362 m i *ᵥ η=w := hwη
    have hη' := (border_radical132 (literalBorderFirst365 m T i) (literalBorderHess365 m T i) η).mp ⟨τ,hη⟩
    refine ⟨η,he'.symm ▸ hwS,⟨LinearMap.mem_ker.mpr hη'.1,?_⟩,?_⟩
    · intro v hv
      exact hη'.2 v (LinearMap.mem_ker.mp hv)
    · apply Subtype.ext
      change R.mkQ (literalPairMatrix362 m i *ᵥ η)=y.val.val
      rwa [he']
  exact hUp m T hp hm hf hs hG hD (oldPairPlane449 m T) (outerPairPlane449 m Z)
    B hA hB hC hContact

#print axioms full_canonical_contact_upper449
end
end RectangularH3.FortyEight.SmallWide
