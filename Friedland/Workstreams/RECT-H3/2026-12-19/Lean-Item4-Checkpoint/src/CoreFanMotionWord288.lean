import CoreFanMotionPArc287

/-! Uniform support representatives are columns/combinations of ONE
moving word, not arcs chosen from independent samples of the flag. -/
namespace RectangularH3.Projective.MotionLift
open Matrix LinearMap Module Polynomial
noncomputable section
variable {K I J V R U : Type*} [Field K] [Infinite K]
  [Fintype I] [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V] [Fintype R]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]

theorem higher_charge_of_realized_word288
    (B : Matrix I J K) (X : Matrix V J K) (dB : U →ₗ[K] Matrix I J K)
    (W₀ : Matrix V R K)
    (P : Submodule K (Module.Dual K (V → K)))
    (hP : LinearMap.range ((dotProductEquiv K V).toLinearMap.comp W₀.mulVecLin)=P)
    (hPZ : P≤((LinearMap.ker B.mulVecLin).map X.mulVecLin).dualAnnihilator)
    (dP : U →ₗ[K] (P →ₗ[K] Module.Dual K (V → K) ⧸ P))
    (hPaths : ∀ u : U, ∃ (F : Matrix I J K[X]) (W : Matrix V R K[X])
      (v : Matrix V R K) (e : K[X]) (s : K),
      e.eval 0≠0 ∧ atParam F 0=B ∧
      (∀ t : K, e.eval t≠0 → (atParam F t).rank≤B.rank) ∧
      pCoeff 1 F=s • B+dB u ∧
      atParam W 0=W₀ ∧ pCoeff 1 W=s • W₀+v ∧
      (∀ x : R → K, ∀ hx : dotProductEquiv K V (W₀ *ᵥ x)∈P,
        dP u ⟨_,hx⟩=P.mkQ (dotProductEquiv K V (v *ᵥ x))) ∧
      ∀ t : K, e.eval t≠0 → ∀ x : R → K,
        dotProductEquiv K V (atParam W t *ᵥ x) ∈
          ((LinearMap.ker (atParam F t).mulVecLin).map X.mulVecLin).dualAnnihilator)
    (ν r w c : ℕ) (hν : 0<ν)
    (hSplit : finrank K P=c ∨
      finrank K P=finrank K ((LinearMap.ker B.mulVecLin).map X.mulVecLin).dualAnnihilator)
    (hRank : finrank K (LinearMap.range dP)+c*finrank K P=ν+r*w) :
    let Z := ((LinearMap.ker B.mulVecLin).map X.mulVecLin).dualAnnihilator
    ∃ dZ : U →ₗ[K] (Z →ₗ[K] Module.Dual K (V → K) ⧸ Z),
      (∀ u p, Submodule.factor hPZ (dP u p)=dZ u ⟨p.val,hPZ p.property⟩) ∧
      1+r*w ≤ finrank K (LinearMap.range dZ)+c*finrank K Z := by
  apply higher_charge_of_realized_support_arcs287 B X dB P hPZ dP _ ν r w c hν hSplit hRank
  intro u
  obtain ⟨F,W,v,e,s,he,hF0,hMax,hF1,hW0,hW1,hPW,hLift⟩ := hPaths u
  refine ⟨F,e,s,he,hF0,hMax,hF1,fun p => ?_⟩
  have hp : p.val ∈ LinearMap.range ((dotProductEquiv K V).toLinearMap.comp W₀.mulVecLin) := by
    exact Eq.mpr (congrArg (fun Q : Submodule K (Module.Dual K (V → K)) => p.val ∈ Q) hP) p.property
  obtain ⟨x,hx⟩ := hp
  let A : Matrix R Unit K := Matrix.of fun i _ => x i
  let N := W*A.map Polynomial.C
  have hN (t : K) : atParam N t=atParam W t*A := by
    simp [N,atParam_mul,atParam_const]
  have hcol (t : K) : (atParam N t).col ()=atParam W t *ᵥ x := by
    rw [hN]
    rfl
  refine ⟨N,v*A,?_,?_,?_,fun t ht => ?_⟩
  · rw [hcol,hW0]
    exact hx
  · have hA1 : pCoeff 1 (A.map Polynomial.C)=0 := by
      ext i j
      simp [pCoeff]
    have hCoeff : pCoeff 1 N=pCoeff 1 W*A := by
      change pCoeff 1 (W*A.map Polynomial.C)=_
      rw [pCoeff_mul_one,hA1,Matrix.mul_zero,add_zero,coeff_zero_matrix132,atParam_const]
    rw [hCoeff,hW1,hN,hW0,Matrix.add_mul,Matrix.smul_mul]
  · have hx' : dotProductEquiv K V (W₀ *ᵥ x)=p.val := hx
    have hmem : dotProductEquiv K V (W₀ *ᵥ x) ∈ P := by rw [hx']; exact p.property
    rw [show (v*A).col ()=v *ᵥ x by rfl]
    exact (congrArg (dP u) (Subtype.ext hx')).symm.trans (hPW x hmem)
  · rw [hcol]
    exact hLift t ht x

#print axioms higher_charge_of_realized_word288
end
end RectangularH3.Projective.MotionLift
