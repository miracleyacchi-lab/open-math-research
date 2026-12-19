import CoreFanFoldedWidthBridge514
import CoreFanUpperRawReplay499
import CoreFanGoodGramBasic510

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial RectangularH3.Contact
noncomputable section

theorem folded_gram_projection_width515 {a b c r : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] (s : I ⊕ J ≃ Fiber293 a b c)
    (hR : ∀ u : Arm293 a b c r → ℂ,
      ((literalJacPoly294 a b c r).map (eval u)).rank≤Fintype.card I)
    (hSeed : ∃ u : Arm293 a b c r → ℂ, Function.Injective
      (((literalJacPoly294 a b c r).map (eval u)).submatrix _root_.id (s ∘ Sum.inl)).mulVec) :
    Generic (fun x : Arm293 a b c r ⊕ J → ℂ =>
      let m := literalMarkOf294 (x ∘ Sum.inl)
      let T := slices293 (fun p => eval x (fanRawWord307 s p))
      (∀ i, 2 ≤ finrank ℂ (ker (fixedPairMatrix364 m i*T).mulVecLin)) →
      ∀ i, let A := (fixedPairMatrix364 m i).mulVecLin
        (actualCoefficient460 Sum.inl (fanRawWord307 s) x ∅).map A =
          (range T.mulVecLin).map A) := by
  classical
  obtain ⟨g,hg,hSat⟩ := literal_full_support_saturation368 s
  let G := ∏ i, g i
  have hG : G ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hg i)
  have hOpen : Generic (fun x : Arm293 a b c r ⊕ J → ℂ => eval x G≠0) :=
    ⟨G,hG,fun _ h => h⟩
  apply ((fan_raw_word_den_open307 s hSeed).and hOpen).mono
  intro x ⟨hD,hx⟩
  dsimp only
  intro hs i
  let m := literalMarkOf294 (x ∘ Sum.inl)
  let T := slices293 (fun p => eval x (fanRawWord307 s p))
  obtain ⟨hm,hf⟩ := good_gram_basic510 s hR x hD
  have hp : literalMarkPack294 m = x ∘ Sum.inl := by
    funext ⟨j,k⟩
    rcases k with k | (k|k) <;> rfl
  have hBase : eval (Sum.elim (literalMarkPack294 m) (fun _ : J => 0))
      (fanRawPolyDen307 s) ≠ 0 := by
    rw [hp,fan_raw_poly_eval_den307,fan_raw_poly_eval_pivot307]
    rw [fan_raw_poly_eval_den307,fan_raw_poly_eval_pivot307] at hD
    exact hD
  have hRep : upperRawPoint447 s m T=x := upper_raw_replay499 s x hD
  have hgi (j) : eval x (g j) ≠ 0 := by
    rw [show G = ∏ i, g i from rfl,map_prod] at hx
    exact Finset.prod_ne_zero_iff.mp hx j (Finset.mem_univ _)
  have hSat' := hSat m T hR hm (show literalJac293 m *ᵥ (fun p => T p.1 p.2)=0 from hf)
    hs hBase (fun j => by change eval (upperRawPoint447 s m T) (g j) ≠ 0; rw [hRep]; exact hgi j)
  apply folded_projection_image_eq514 Sum.inl (fanRawWord307 s) x hf i
  rw [actual_contact_stationary370, hSat']
  exact (le_iSup (fun j => (ker (literalBorderFirst365 m T j)).map
      (literalPairMatrix362 m j).mulVecLin) i).trans le_sup_right

#print axioms folded_gram_projection_width515
end
end RectangularH3.FortyEight.SmallWide
