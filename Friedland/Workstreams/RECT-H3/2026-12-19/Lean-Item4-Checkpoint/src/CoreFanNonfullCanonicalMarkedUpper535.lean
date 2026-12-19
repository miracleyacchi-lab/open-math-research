import CoreFanFullCanonicalUpper449
import CoreFanNonfullActualUpper534

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial RectangularH3.Contact RectangularH3.Projective.MotionLift
noncomputable section
/-- Instantiate the nonfull-support comparison with the actual marked
old/enlarged pair kernels and actual quotient contact images. No
external choice of the labelled subspaces or their lifts is needed. -/
theorem nonfull_canonical_marked_upper535 {a b c r : ℕ} {I J : Type*}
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
        T.rank<c →
        (∀ n : Mark293 a b c r, (literalJac293 n).rank≤(literalJac293 m).rank) →
        literalJac293 m *ᵥ (fun p => T p.1 p.2)=0 →
        (∀ (n : Mark293 a b c r) (g : Fiber293 a b c → ℂ),
          (literalJac293 n).rank = (literalJac293 m).rank →
          literalJac293 n *ᵥ g=0 → (slices293 g).rank≤T.rank) →
        let x₀ := upperRawPoint447 s m T
        eval x₀ g≠0 →
        eval (Sum.elim (literalMarkPack294 m) (fun _ : J => 0)) (fanRawPolyDen307 s)≠0 →
        let S := extendedContact308 Sum.inl (fanRawWord307 s) x₀
        let Z := ker (F.map (eval x₀)).mulVecLin
        let R := rawRadialSpan313 (literalMarkPack294 m)
        let B := actualContactPlane449 m T S R
        Z = range T.mulVecLin ∧
        finrank ℂ (labelledContactTensor403 (outerPairPlane449 m Z) B)+T.rank*finrank ℂ (S.map R.mkQ) ≤
          finrank ℂ (labelledContactTensor403 (fun i => Submodule.span ℂ {T.mulVecLin.rangeRestrict (m.z i)}) B)+finrank ℂ Z*finrank ℂ (S.map R.mkQ) := by
  classical
  obtain ⟨d,F,g,hg,hUp⟩ := nonfull_actual_contact_upper534 s hR hSeed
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
  let A (i : Fin r) := Submodule.span ℂ {T.mulVecLin.rangeRestrict (m.z i)}
  have hA (i : Fin r) : T.mulVecLin.rangeRestrict (m.z i) ∈ A i :=
    Submodule.subset_span (Set.mem_singleton _)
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
  obtain ⟨hAlign,hUp⟩ := hUp m T hp hm hf hs hG hD
  exact ⟨hAlign,hUp A (outerPairPlane449 m Z) B hA hB hC hContact⟩

#print axioms nonfull_canonical_marked_upper535
end
end RectangularH3.FortyEight.SmallWide
