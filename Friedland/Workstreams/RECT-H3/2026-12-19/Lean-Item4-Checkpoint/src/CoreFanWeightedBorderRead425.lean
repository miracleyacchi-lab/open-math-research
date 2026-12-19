import CoreFanPhysicalActualTransport344

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial
open scoped Matrix
noncomputable section

/-- Every original bordered velocity is killed by the physical second
projection, not only a chosen basis or a candidate record. -/
theorem fan_weighted_border_second425 {a b c r : ℕ} {σ N : Type*}
    [AddCommGroup N] [Module ℂ N]
    (e : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (z : σ → ℂ) (i : Fin r)
    (Q : (Fin b → ℂ) →ₗ[ℂ] N) (hQ : ker Q=extendedLow309 e f z i)
    (w : Col302 a b c → ℂ)
    (hw : ((extendedBorder308 e f i).map (eval z))*ᵥ w=0) :
    Q (fun j => w (.inl (.inr j)))=0 := by
  let u : PairArm300 a b → ℂ := fun p => w (.inl p)
  apply mem_ker.mp
  rw [hQ]
  refine ⟨u,?_,?_⟩
  · change ((pairPoly300 i).map (eval (z ∘ e))).mulVecLin u ∈ extendedContact308 e f z
    have he : ((pairPoly300 i).map (eval (z ∘ e))).mulVecLin u =
        ((contactImagePoly300 i).map (eval (z ∘ e))) *ᵥ w := by
      funext p
      change (((pairPoly300 i).map (eval (z ∘ e))) *ᵥ u) p=_
      rw [pair_tangent_eval300,contact_image_eval300]
    rw [he]
    unfold extendedContact308 actualContactSum302
    apply (le_sup_left :
      (⨆ j : Fin r, (ker ((literalBorder300 j (fun t => C (eval z (f t)))).map (eval (z ∘ e))).mulVecLin).map
        ((contactImagePoly300 j).map (eval (z ∘ e))).mulVecLin) ≤ _)
    apply (le_iSup (fun j : Fin r => (ker ((literalBorder300 j (fun t => C (eval z (f t)))).map (eval (z ∘ e))).mulVecLin).map
      ((contactImagePoly300 j).map (eval (z ∘ e))).mulVecLin) i)
    refine ⟨w,mem_ker.mpr ?_,rfl⟩
    rw [← extendedBorder_eval308 e f i z]
    exact hw
  · funext j
    exact pair_second_eval301 (z ∘ e) u j

#print axioms fan_weighted_border_second425
end
end RectangularH3.FortyEight.SmallWide
