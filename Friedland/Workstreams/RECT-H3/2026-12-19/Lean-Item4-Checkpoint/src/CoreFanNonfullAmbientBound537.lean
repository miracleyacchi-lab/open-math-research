import CoreFanNonfullCanonicalMarkedUpper535
import CoreFanNonfullCoefficientAlign536
import CoreFanContactTensorAmbient496
import CoreFanNativeNonfullRank511

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial RectangularH3.Contact
noncomputable section

/-- Native nonfull upper bound in precisely the ambient coefficient
tensor used by the weighted/folded lower bounds. -/
theorem nonfull_ambient_bound537 {a b c r : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (s : I ⊕ J ≃ Fiber293 a b c)
    (hR : ∀ u : Arm293 a b c r → ℂ,
      ((literalJacPoly294 a b c r).map (eval u)).rank ≤ Fintype.card I)
    (hSeed : ∃ u : Arm293 a b c r → ℂ,
      Function.Injective (((literalJacPoly294 a b c r).map (eval u)).submatrix _root_.id
        (s ∘ Sum.inl)).mulVec) :
    ∃ g : MvPolynomial (Arm293 a b c r ⊕ J) ℂ, g ≠ 0 ∧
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
        let R := rawRadialSpan313 (literalMarkPack294 m)
        let B := actualContactPlane449 m T S R
        finrank ℂ (labelledContactTensor403
          (fun i => actualCoefficient460 Sum.inl (fanRawWord307 s) x₀ {i}) B) ≤
        finrank ℂ (labelledContactTensor403
          (fun i => Submodule.span ℂ {T.mulVecLin.rangeRestrict (m.z i)}) B) := by
  obtain ⟨d,F,g,hg,hUp⟩ := nonfull_canonical_marked_upper535 s hR hSeed
  refine ⟨g,hg,?_⟩
  intro m T hp hm hf hSupp
  dsimp only
  intro hG hD
  obtain ⟨hAlign,hU⟩ := hUp m T hp hm hf hSupp hG hD
  let x₀ := upperRawPoint447 s m T
  let S := extendedContact308 Sum.inl (fanRawWord307 s) x₀
  let Z := ker (F.map (eval x₀)).mulVecLin
  let R := rawRadialSpan313 (literalMarkPack294 m)
  let B := actualContactPlane449 m T S R
  have hJ : ((literalJacPoly294 a b c r).map (eval (literalMarkPack294 m))) *ᵥ
      (fun i => T i.1 i.2)=0 := by rw [eval_literalJac294,literalMarkOf_pack294]; exact hf
  have hWord : (fun i => eval x₀ (fanRawWord307 s i)) = fun i => T i.1 i.2 :=
    (exact_gram_free363 s (literalMarkPack294 m) _ (hR _) hJ hD).2
  have ht : slices293 (fun i => eval x₀ (fanRawWord307 s i))=T := by rw [hWord]; rfl
  have hMark : literalMarkOf294 (x₀ ∘ Sum.inl)=m := literalMarkOf_pack294 m
  have hCon : literalJac293 (literalMarkOf294 (x₀ ∘ Sum.inl)) *ᵥ
      (fun i => eval x₀ (fanRawWord307 s i))=0 := by rw [hMark,hWord]; exact hf
  have hNS := fan_actual_nonfull_contact340 Sum.inl (fanRawWord307 s) x₀ hCon
    (by rw [hMark]; exact hm) (by rw [hMark,ht]; exact hSupp) (by rwa [ht])
  have hCoeff := nonfull_coefficient_align536 Sum.inl (fanRawWord307 s) x₀ hNS
  rw [ht] at hCoeff
  have hA : Z = actualCoefficient460 Sum.inl (fanRawWord307 s) x₀ ∅ := hAlign.trans hCoeff.symm
  have hAxes : (fun i => (outerPairPlane449 m Z i).map Z.subtype) =
      fun i => actualCoefficient460 Sum.inl (fanRawWord307 s) x₀ {i} := by
    funext i
    rw [hA]
    have h := actual_outer_axis492 Sum.inl (fanRawWord307 s) x₀ i
    dsimp only at h
    rwa [hMark] at h
  have hRank := contact_tensor_axis_rank496 Z.subtype Subtype.val_injective (outerPairPlane449 m Z) B
  rw [hAxes] at hRank
  change finrank ℂ (labelledContactTensor403 (outerPairPlane449 m Z) B) + _ ≤
    _ + finrank ℂ Z*finrank ℂ (S.map R.mkQ) at hU
  rw [hRank,show Z = range T.mulVecLin from hAlign] at hU
  exact Nat.le_of_add_le_add_right hU

#print axioms nonfull_ambient_bound537
end
end RectangularH3.FortyEight.SmallWide
