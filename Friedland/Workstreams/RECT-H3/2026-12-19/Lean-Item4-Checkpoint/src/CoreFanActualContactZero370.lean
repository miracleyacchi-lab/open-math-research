import CoreFanActualContactSecond370
import CoreFanDefectSlice315

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Contact
noncomputable section

/-- At a marked pair with nullity at most one and c>L, the original
quotient contact intersection is zero at that mark; this does not
exclude a global rank stratum. -/
theorem actual_contact_intersection_zero370 {a b c r : ℕ} {σ : Type*}
    (e : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ) (x : σ → ℂ)
    (hf : literalJac293 (literalMarkOf294 (x ∘ e)) *ᵥ (fun i => eval x (f i)) = 0)
    (i : Fin r) (x₀ : Fin a) (y₀ : Fin b)
    (hx : (literalMarkOf294 (x ∘ e)).x i x₀ ≠ 0)
    (hy : (literalMarkOf294 (x ∘ e)).y i y₀ ≠ 0) (hc : L a b < c)
    (hsmall : finrank ℂ (ker (fixedPairMatrix364 (literalMarkOf294 (x ∘ e)) i *
      slices293 (fun p => eval x (f p))).mulVecLin) ≤ 1) :
    let R := rawRadialSpan313 (x ∘ e)
    (extendedContact308 e f x).map R.mkQ ⊓
      (rawPairTangent313 (x ∘ e) i).map R.mkQ = ⊥ := by
  dsimp only
  apply Submodule.finrank_eq_zero.mp
  by_contra hp
  have htwo := actual_contact_second_preimage370 e f x hf i x₀ y₀ hx hy hc (Nat.pos_of_ne_zero hp)
  exact (not_le_of_gt (by decide : 1 < 2)) (htwo.trans hsmall)

theorem actual_contact_gram_intersection_zero370 {a b c r : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (s : I ⊕ J ≃ Fiber293 a b c) (h : ¬ ComplexSpan a b c r)
    (hR : ∀ u : Arm293 a b c r → ℂ,
      ((literalJacPoly294 a b c r).map (eval u)).rank ≤ Fintype.card I)
    (hSeed : ∃ u : Arm293 a b c r → ℂ,
      Function.Injective (((literalJacPoly294 a b c r).map (eval u)).submatrix
        _root_.id (s ∘ Sum.inl)).mulVec)
    (x₀ : Fin a) (y₀ : Fin b) (hc : L a b < c) :
    Generic (fun x : Arm293 a b c r ⊕ J → ℂ =>
      let u := x ∘ Sum.inl
      let T := slices293 (fun i => eval x (fanRawWord307 s i))
      let R := rawRadialSpan313 u
      let S := (extendedContact308 Sum.inl (fanRawWord307 s) x).map R.mkQ
      let U := fun i : Fin r => (rawPairTangent313 u i).map R.mkQ
      ∀ i, finrank ℂ (ker (fixedPairMatrix364 (literalMarkOf294 u) i * T).mulVecLin) ≤ 1 →
        S ⊓ U i = ⊥) := by
  refine (((fan_nonzero_pair_open313 (σ:=Arm293 a b c r ⊕ J) Sum.inl x₀ y₀).and
    (fan_defect_slice_max_open315 h s hR hSeed))).mono ?_
  intro x ⟨hMark,hf,_,_⟩
  dsimp only
  intro i hi
  rw [eval_literalJac294] at hf
  exact actual_contact_intersection_zero370 Sum.inl (fanRawWord307 s) x hf i x₀ y₀
    (hMark i).1 (hMark i).2 hc hi

#print axioms actual_contact_intersection_zero370
#print axioms actual_contact_gram_intersection_zero370
end
end RectangularH3.FortyEight.SmallWide
