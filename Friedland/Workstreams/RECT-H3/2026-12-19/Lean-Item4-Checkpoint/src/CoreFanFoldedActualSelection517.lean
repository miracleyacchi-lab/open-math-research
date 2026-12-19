import CoreFanFoldedGramWidth515
import CoreFanFoldedSelectedLocal516

namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module MvPolynomial Matrix RectangularH3.Contact
noncomputable section

/-- The two geometric ingredients of the folded selection at any
prescribed test label on one common original Gram open. Arbitrary
outside selections are not assumed independent. -/
theorem folded_actual_selection517 {a b c r : ℕ} {I J : Type}
    [Fintype I] [DecidableEq I] [Fintype J] (s : I ⊕ J ≃ Fiber293 a b c)
    (hR : ∀ u : Arm293 a b c r → ℂ,
      ((literalJacPoly294 a b c r).map (eval u)).rank≤Fintype.card I)
    (hSeed : ∃ u : Arm293 a b c r → ℂ, Function.Injective
      (((literalJacPoly294 a b c r).map (eval u)).submatrix _root_.id (s ∘ Sum.inl)).mulVec) :
    Generic (fun x : Arm293 a b c r ⊕ J → ℂ =>
      let m := literalMarkOf294 (x ∘ Sum.inl)
      let T := slices293 (fun p => eval x (fanRawWord307 s p))
      let Z := actualCoefficient460 Sum.inl (fanRawWord307 s) x
      (∀ i, T *ᵥ m.z i ∈ Z {i}) ∧
      ((∀ i, 2 ≤ finrank ℂ (ker (fixedPairMatrix364 m i*T).mulVecLin)) →
      ∀ j, Submodule.span ℂ (m.z '' {i | i≠j})=⊤ →
        let A := (fixedPairMatrix364 m j).mulVecLin
        ∃ (K : Type) (u : K ↪ {i : Fin r // i≠j}),
          Nat.card K = finrank ℂ ((Z ∅).map A) ∧
          LinearIndependent ℂ (fun i => A (T *ᵥ m.z (u i).val)) ∧
          Submodule.span ℂ (Set.range (fun i => A (T *ᵥ m.z (u i).val))) = (Z ∅).map A)) := by
  apply ((fan_raw_word_den_open307 s hSeed).and (folded_gram_projection_width515 s hR hSeed)).mono
  intro x ⟨hD,hWidth⟩
  dsimp only
  let m := literalMarkOf294 (x ∘ Sum.inl)
  let T := slices293 (fun p => eval x (fanRawWord307 s p))
  obtain ⟨_,hf⟩ := good_gram_basic510 s hR x hD
  refine ⟨(folded_actual_mark_local513 Sum.inl (fanRawWord307 s) x hf).2,?_⟩
  intro hs j hz
  let A := (fixedPairMatrix364 m j).mulVecLin
  have hSpan := folded_outside_image_span513 T.mulVecLin m.z {i | i≠j} hz
  have hSet : Set.range (fun i : {i : Fin r // i≠j} => T *ᵥ m.z i.val) =
      (T.mulVecLin ∘ m.z) '' {i | i≠j} := by
    ext q
    exact ⟨fun ⟨i,hi⟩ => ⟨i.val,i.property,hi⟩,
      fun ⟨i,hi,hq⟩ => ⟨⟨i,hi⟩,hq⟩⟩
  have hSelected : Submodule.span ℂ (Set.range (fun i : {i : Fin r // i≠j} =>
      A (T *ᵥ m.z i.val))) = (actualCoefficient460 Sum.inl (fanRawWord307 s) x ∅).map A := by
    have he : Set.range (fun i : {i : Fin r // i≠j} => A (T *ᵥ m.z i.val)) =
        A '' Set.range (fun i : {i : Fin r // i≠j} => T *ᵥ m.z i.val) := by
      ext q
      exact ⟨fun ⟨i,hi⟩ => ⟨_,⟨i,rfl⟩,hi⟩,
        fun ⟨_,⟨i,rfl⟩,hq⟩ => ⟨i,hq⟩⟩
    rw [he,← Submodule.map_span,hSet,hSpan]
    exact (hWidth hs j).symm
  exact folded_selected_local516 A _ (fun i => T *ᵥ m.z i) j hSelected

#print axioms folded_actual_selection517
end
end RectangularH3.FortyEight.SmallWide
