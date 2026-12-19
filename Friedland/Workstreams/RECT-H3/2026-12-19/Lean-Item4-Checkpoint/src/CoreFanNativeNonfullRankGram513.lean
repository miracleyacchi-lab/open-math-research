import CoreFanNativeNonfullRank511
import CoreFanGenericRadialIndependent511
import CoreFanRadialIntersection314

namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module Matrix MvPolynomial RectangularH3.Contact

theorem native_nonfull_old_rank_gram513 {a b c r : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (s : I ⊕ J ≃ Fiber293 a b c) (h : ¬ ComplexSpan a b c r)
    (hR : ∀ u : Arm293 a b c r → ℂ,
      ((literalJacPoly294 a b c r).map (eval u)).rank ≤ Fintype.card I)
    (hSeed : ∃ u : Arm293 a b c r → ℂ, Function.Injective
      (((literalJacPoly294 a b c r).map (eval u)).submatrix _root_.id (s ∘ Sum.inl)).mulVec)
    (ha : 0<a) (hb : 0<b) (hsize : r-1≤(a-1)*(b-1)) (hr : r≤a*b) :
    Generic (fun x : Arm293 a b c r ⊕ J → ℂ =>
    let G := slices293 (fun i => eval x (fanRawWord307 s i))
    let m := literalMarkOf294 (x ∘ Sum.inl)
    let S := extendedContact308 Sum.inl (fanRawWord307 s) x
    let R := rawRadialSpan313 (x ∘ Sum.inl)
    let E := finrank ℂ ((Fin a × Fin b → ℂ) ⧸ R)
    let B := actualContactPlane449 m G S R
    G.rank < c →
    finrank ℂ (labelledContactTensor403 (fun i => Submodule.span ℂ {G.mulVecLin.rangeRestrict (m.z i)}) B)
      + (c-G.rank)*(E-G.rank) + r*(a+b+c) =
        (∑ i, finrank ℂ (B i)) + 2*r + (literalJac293 m).rank) := by
  let e : Arm293 a b c r ↪ Arm293 a b c r ⊕ J := ⟨Sum.inl,Sum.inl_injective⟩
  apply (((fan_defect_slice_max_open315 h s hR hSeed).and
    (generic_radial_independent511 e hr)).and
    (fan_all_radial_intersections_open314 ha hb hsize e)).mono
  intro x ⟨⟨⟨hf,hMax,hSupp⟩,hInd⟩,hRad⟩
  dsimp only
  intro hp
  rw [eval_literalJac294] at hf
  exact native_nonfull_old_rank511 Sum.inl (fanRawWord307 s) x hf hMax hSupp hInd hRad hp

#print axioms native_nonfull_old_rank_gram513
end RectangularH3.FortyEight.SmallWide
