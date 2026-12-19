import CoreFanRationalStack415
import CoreFanActualContactRank370
import CoreFanWeightedFlagMatrix382

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap RectangularH3.Projective
noncomputable section

def polynomialWordSlice419 {a b c : ℕ}
    (V : Matrix (Fiber293 a b c) Unit (Polynomial ℂ)) :
    Matrix (Fin a × Fin b) (Fin c) (Polynomial ℂ) :=
  Matrix.of fun i j => V (i,j) ()

/-- On a genuine conormal arc, every polynomial numerator column of
the original support solves the same polynomial outer-flag kernel.
The proof uses literal support containment at each regular parameter. -/
theorem actual_word_solves_outer419 {a b c r d : ℕ} {σ : Type*}
    (inc : Arm293 a b c r → σ) (word : Fiber293 a b c → MvPolynomial σ ℂ)
    (B : Matrix (Fin d) (Fin a × Fin b) (MvPolynomial σ ℂ))
    (M : Matrix (Fin d) (Fin a × Fin b) (Polynomial ℂ))
    (N : Matrix (Fiber293 a b c) Unit (Polynomial ℂ))
    (x : ℂ → σ → ℂ) (g : Polynomial ℂ) (hg : g.eval 0≠0)
    (s : ℂ → ℂ)
    (hWord : ∀ t, g.eval t≠0 → atParam (polynomialWordSlice419 N) t =
      s t • slices293 (fun i => eval (x t) (word i)))
    (hKernel : ∀ t, g.eval t≠0 → ker (atParam M t).mulVecLin=ker (B.map (eval (x t))).mulVecLin)
    (hFlag : ∀ t, g.eval t≠0 → ∀ u, u∈ker (B.map (eval (x t))).mulVecLin ↔
      dotProductEquiv ℂ (Fin a × Fin b) u ∈ (extendedContact308 inc word (x t)).dualAnnihilator)
    (hJac : ∀ t, g.eval t≠0 →
      literalJac293 (literalMarkOf294 (x t ∘ inc)) *ᵥ (fun i => eval (x t) (word i))=0) :
    M * polynomialWordSlice419 N=0 := by
  classical
  apply matrix_zero_on_principal415 _ g hg
  intro t ht
  change (M * polynomialWordSlice419 N).map (Polynomial.evalRingHom t)=0
  rw [Matrix.map_mul]
  change atParam M t * atParam (polynomialWordSlice419 N) t=0
  rw [hWord t ht,Matrix.mul_smul]
  have hz : atParam M t * slices293 (fun i => eval (x t) (word i))=0 := by
    ext i j
    let G := slices293 (fun i => eval (x t) (word i))
    have h := (actual_flag_support_comparison370 inc word (x t) (hJac t ht)).1
    have hmem : dotProductEquiv ℂ (Fin a × Fin b) (G.col j) ∈
        (extendedContact308 inc word (x t)).dualAnnihilator := by
      apply h
      exact ⟨Pi.single j 1, congrArg (dotProductEquiv ℂ (Fin a × Fin b))
        (Matrix.mulVec_single_one G j)⟩
    have hk : G.col j∈ker (atParam M t).mulVecLin := (hKernel t ht).symm ▸ (hFlag t ht _).mpr hmem
    exact congrFun (LinearMap.mem_ker.mp hk) i
  rw [hz,smul_zero]

#print axioms actual_word_solves_outer419
end
end RectangularH3.FortyEight.SmallWide
