import CoreFanNonfullAmbientBound537
import CoreFanNativeNonfullRankGram513
import CoreFanUpperRawReplay499

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial RectangularH3.Contact

set_option maxHeartbeats 1400000 in
/-- Exact native upper charge, simultaneously evaluated at the same
generic Gram point as the existing lower-bound machinery. -/
theorem nonfull_gram_bound538 {a b c r : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (s : I ⊕ J ≃ Fiber293 a b c) (h : ¬ ComplexSpan a b c r)
    (hR : ∀ u : Arm293 a b c r → ℂ,
      ((literalJacPoly294 a b c r).map (eval u)).rank ≤ Fintype.card I)
    (hSeed : ∃ u : Arm293 a b c r → ℂ,
      Function.Injective (((literalJacPoly294 a b c r).map (eval u)).submatrix _root_.id
        (s ∘ Sum.inl)).mulVec)
    (ha : 0<a) (hb : 0<b) (hsize : r-1≤(a-1)*(b-1)) (hr : r≤a*b) :
    Generic (fun x : Arm293 a b c r ⊕ J → ℂ =>
      let u := x ∘ Sum.inl
      let T := slices293 (fun i => eval x (fanRawWord307 s i))
      let m := literalMarkOf294 u
      let S := extendedContact308 Sum.inl (fanRawWord307 s) x
      let R := rawRadialSpan313 u
      let E := finrank ℂ ((Fin a × Fin b → ℂ) ⧸ R)
      let B := actualContactPlane449 m T S R
      T.rank < c →
      finrank ℂ (labelledContactTensor403
        (fun i => actualCoefficient460 Sum.inl (fanRawWord307 s) x {i}) B) +
        (c-T.rank)*(E-T.rank)+r*(a+b+c) ≤
      (∑ i, finrank ℂ (B i)) + 2*r + (literalJac293 m).rank) := by
  obtain ⟨g,hg,hUp⟩ := nonfull_ambient_bound537 s hR hSeed
  have hG : Generic (fun x => eval x g ≠ 0) := ⟨g,hg,fun _ hx => hx⟩
  refine ((((native_nonfull_old_rank_gram513 s h hR hSeed ha hb hsize hr).and
    (fan_defect_slice_max_open315 h s hR hSeed)).and (fan_raw_word_den_open307 s hSeed)).and hG).mono ?_
  intro x ⟨⟨⟨hId,hf,hMax,hSupp⟩,hD⟩,hx⟩
  dsimp only
  intro hp
  let u := x ∘ Sum.inl
  let m := literalMarkOf294 u
  let T := slices293 (fun i => eval x (fanRawWord307 s i))
  have hPack : literalMarkPack294 m = u := by
    funext ⟨i,k⟩
    rcases k with k | (k|k) <;> rfl
  have hReplay : upperRawPoint447 s m T=x := upper_raw_replay499 s x hD
  have hD' : eval (Sum.elim (literalMarkPack294 m) (fun _ : J => 0))
      (fanRawPolyDen307 s)≠0 := by
    rw [hPack,fan_raw_poly_eval_den307,fan_raw_poly_eval_pivot307]
    rw [fan_raw_poly_eval_den307,fan_raw_poly_eval_pivot307] at hD
    exact hD
  rw [eval_literalJac294] at hf
  have hUp' := hUp m T hp hMax hf hSupp (by rwa [hReplay]) hD'
  dsimp only at hUp'
  rw [hReplay,hPack] at hUp'
  exact (Nat.add_le_add_right (Nat.add_le_add_right hUp' _) _).trans_eq (hId hp)

#print axioms nonfull_gram_bound538
end RectangularH3.FortyEight.SmallWide
