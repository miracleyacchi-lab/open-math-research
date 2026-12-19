import CoreFanSameGramMotionCharge558

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial
noncomputable section

/-- The fixed marked radial span has simultaneous lifts through the original
border kernel and its first derivative. This uses the actual radial columns,
not an independent choice of a radial frame. -/
theorem original_radial_lift562 {a b c r : ℕ} {I : Type*} {D : I → Type*}
    [∀ i,Fintype (D i)] {σ : Type*}
    (inc : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (x : σ → ℂ) (B : (i : I) → D i → Fin a × Fin b → ℂ)
    (basis : Fin c → I) (mark : Fin r → I) (S : Matrix (Fin c) (Fin c) ℂ)
    (P : Fin r → Matrix (Fin a × Fin b) (PairArm300 a b) ℂ)
    (g : Matrix ((i : I) × D i) Unit ℂ) :
    let A := (extendedStack308 inc f).map (eval x)
    let X := (stackContact302 (a:=a) (b:=b) (c:=c) (r:=r)).map (eval (x ∘ inc))
    let dA := actualBorderDerivative550 B basis mark S P g
    rawRadialSpan313 (x ∘ inc) ≤ ((ker A.mulVecLin) ⊓ (ker dA.mulVecLin)).map X.mulVecLin := by
  classical
  dsimp only
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  let v : Frame302 a b c r → ℂ := Pi.single (.inr i) 1
  refine ⟨v,⟨mem_ker.mpr ?_,mem_ker.mpr ?_⟩,?_⟩
  · change (extendedStack308 inc f).map (eval x) *ᵥ v = 0
    funext j
    simp [v, Matrix.mulVec, dotProduct, extendedStack308]
  · change (actualBorderDerivative550 B basis mark S P g) *ᵥ v = 0
    funext j
    simp [v, Matrix.mulVec, dotProduct, frozenWordStack542]
  · change (stackContact302.map (eval (x ∘ inc)) *ᵥ v) = _
    funext j
    simp [v, Matrix.mulVec, dotProduct, stackContact302, literalRadial302, literalMarkOf294, Pi.single_apply]

#print axioms original_radial_lift562
end
end RectangularH3.FortyEight.SmallWide
