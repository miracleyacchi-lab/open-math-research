import CoreFanRadialPlaneJet421

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial RectangularH3.Projective
open RectangularH3.Projective.MotionLift hiding atParam atParam_mul atParam_const pCoeff
noncomputable section

/-- An exact outer-kernel section on the actual rational chart solves
the moving radial equations identically. Together with the initial
pair motion lying in the actual contact span, its normal first jet
annihilates the base radial span. -/
theorem actual_outer_radial_jet422 {a b c r d : ℕ} {σ : Type*}
    (e : Arm293 a b c r → σ) (word : Fiber293 a b c → MvPolynomial σ ℂ)
    (B : Matrix (Fin d) (Fin a × Fin b) (MvPolynomial σ ℂ))
    (m v : Mark293 a b c r) (x : ℂ → σ → ℂ)
    (g : Polynomial ℂ) (hg : g.eval 0≠0)
    (N : Matrix (Fin d) (Fin a × Fin b) (Polynomial ℂ))
    (V : Matrix (Fin a × Fin b) Unit (Polynomial ℂ)) (hV : N*V=0)
    (hMarks : ∀ t, g.eval t≠0 → x t ∘ e=literalMarkPack294 (affineMarks357 m v t))
    (hKernel : ∀ t, g.eval t≠0 → ker (atParam N t).mulVecLin=ker (B.map (eval (x t))).mulVecLin)
    (hFlag : ∀ t, g.eval t≠0 → ∀ u, u∈ker (B.map (eval (x t))).mulVecLin ↔
      dotProductEquiv ℂ (Fin a × Fin b) u∈(extendedContact308 e word (x t)).dualAnnihilator)
    (hTangent : ∀ i, literalPairMatrix362 m i *ᵥ pairMotion362 v i ∈
      extendedContact308 e word (x 0)) :
    ∀ w ∈ rawRadialSpan313 (literalMarkPack294 m), (pCoeff 1 V).col () ⬝ᵥ w=0 := by
  classical
  have hz (t : ℂ) (ht : g.eval t≠0) :
      dotProductEquiv ℂ (Fin a × Fin b) ((atParam V t).col ()) ∈
        (extendedContact308 e word (x t)).dualAnnihilator := by
    apply (hFlag t ht _).mp
    rw [← hKernel t ht]
    apply LinearMap.mem_ker.mpr
    have h : atParam (N*V) t=0 := by
      rw [hV]
      ext i j
      exact map_zero (Polynomial.evalRingHom t)
    rw [atParam_mul] at h
    funext i
    exact congrFun (congrFun h i) ()
  have hPath : (movingRadials421 m v).transpose*V=0 := by
    apply matrix_zero_on_principal415 _ g hg
    intro t ht
    rw [atParam_mul]
    ext i j
    cases j
    change (atParam ((movingRadials421 m v).transpose) t) i ⬝ᵥ (atParam V t).col ()=0
    have hRow : (atParam ((movingRadials421 m v).transpose) t) i =
        (atParam (movingRadials421 m v) t).col i := rfl
    have hR : (atParam (movingRadials421 m v) t).col i =
        literalRadial302 (literalMarkPack294 (affineMarks357 m v t)) i := moving_radials_at421 m v t i
    rw [hRow,dotProduct_comm,hR,← hMarks t ht]
    have hr : literalRadial302 (x t ∘ e) i ∈ rawRadialSpan313 (x t ∘ e) :=
      Submodule.subset_span ⟨i,rfl⟩
    exact ((Submodule.mem_dualAnnihilator _).mp (hz t ht)) _
      (fan_actual_contact_contains_radial320 e word (x t) hr)
  refine contact_radial_zero_jet421 m v V hPath (fun i => ?_)
  exact ((Submodule.mem_dualAnnihilator _).mp (hz 0 hg)) _ (hTangent i)

#print axioms actual_outer_radial_jet422
end
end RectangularH3.FortyEight.SmallWide
