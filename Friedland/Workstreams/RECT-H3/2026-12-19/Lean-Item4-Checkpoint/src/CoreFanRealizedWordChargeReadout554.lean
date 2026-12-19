import CoreFanMotionWord288

namespace RectangularH3.Projective.MotionLift
open Matrix LinearMap Module Polynomial
noncomputable section
variable {K I J V R U : Type*} [Field K] [Infinite K]
  [Fintype I] [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V] [Fintype R]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]

/-- The existing word-arc charge, with the canonical whole-border
readout retained for the later physical incidence comparison. -/
theorem higher_charge_of_realized_word_readout554
    (B : Matrix I J K) (X : Matrix V J K) (dB : U →ₗ[K] Matrix I J K)
    (W₀ : Matrix V R K)
    (P : Submodule K (Module.Dual K (V → K)))
    (hP : range ((dotProductEquiv K V).toLinearMap.comp W₀.mulVecLin)=P)
    (hPZ : P≤((ker B.mulVecLin).map X.mulVecLin).dualAnnihilator)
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
          ((ker (atParam F t).mulVecLin).map X.mulVecLin).dualAnnihilator)
    (ν r w c : ℕ) (hν : 0<ν)
    (hSplit : finrank K P=c ∨
      finrank K P=finrank K ((ker B.mulVecLin).map X.mulVecLin).dualAnnihilator)
    (hRank : finrank K (range dP)+c*finrank K P=ν+r*w) :
    let Z := ((ker B.mulVecLin).map X.mulVecLin).dualAnnihilator
    ∃ (Q : Z →ₗ[K] Module.Dual K (I → K))
      (dZ : U →ₗ[K] (Z →ₗ[K] Module.Dual K (V → K) ⧸ Z)),
      (∀ z v, Q z (B *ᵥ v)=z.val (X *ᵥ v)) ∧
      (∀ u z (z' : Module.Dual K (V → K)),
        (∀ v ∈ ker B.mulVecLin, z' (X *ᵥ v)=Q z (dB u *ᵥ v)) →
        dZ u z=Z.mkQ z') ∧
      (∀ u p, Submodule.factor hPZ (dP u p)=dZ u ⟨p.val,hPZ p.property⟩) ∧
      1+r*w ≤ finrank K (range dZ)+c*finrank K Z := by
  dsimp only
  let Z := ((ker B.mulVecLin).map X.mulVecLin).dualAnnihilator
  obtain ⟨Q,dZ,hQ,hRead⟩ := higher_true_border_linear_motion_on_kernel143
    B.mulVecLin X.mulVecLin (Matrix.toLin'.toLinearMap.comp dB)
  have hCompat (u : U) (p : P) :
      Submodule.factor hPZ (dP u p)=dZ u ⟨p.val,hPZ p.property⟩ := by
    obtain ⟨F,W,v,e,s,he,hF0,hMax,hF1,hW0,hW1,hPW,hLift⟩ := hPaths u
    have hp : p.val∈range ((dotProductEquiv K V).toLinearMap.comp W₀.mulVecLin) := hP.symm ▸ p.property
    obtain ⟨x,hx⟩ := hp
    let A : Matrix R Unit K := Matrix.of fun i _ => x i
    let N := W*A.map Polynomial.C
    have hN (t : K) : atParam N t=atParam W t*A := by simp [N,atParam_mul,atParam_const]
    have hcol (t : K) : (atParam N t).col ()=atParam W t *ᵥ x := by rw [hN]; rfl
    have hN0 : dotProductEquiv K V ((atParam N 0).col ())=p.val := by rw [hcol,hW0]; exact hx
    have hN1 : pCoeff 1 N=s • atParam N 0+v*A := by
      have hA1 : pCoeff 1 (A.map Polynomial.C)=0 := by
        apply Matrix.ext
        intro i j
        simp [pCoeff]
      have hCoeff : pCoeff 1 N=pCoeff 1 W*A := by
        change pCoeff 1 (W*A.map Polynomial.C)=_
        rw [pCoeff_mul_one,hA1,Matrix.mul_zero,add_zero,coeff_zero_matrix132,atParam_const]
      rw [hCoeff,hW1,hN,hW0,Matrix.add_mul,Matrix.smul_mul]
    have hNm : dP u p=P.mkQ (dotProductEquiv K V ((v*A).col ())) := by
      have hx' : dotProductEquiv K V (W₀ *ᵥ x)=p.val := hx
      have hmem : dotProductEquiv K V (W₀ *ᵥ x)∈P := by rw [hx']; exact p.property
      exact (congrArg (dP u) (Subtype.ext hx')).symm.trans (hPW x hmem)
    let z : Z := ⟨p.val,hPZ p.property⟩
    have hL (y : J → K) :
        Q z (atParam F 0 *ᵥ y)=dotProductEquiv K V ((atParam N 0).col ()) (X *ᵥ y) := by
      rw [hF0,hN0]
      exact hQ z y
    have hz' (y : J → K) (hy : y∈ker B.mulVecLin) :
        dotProductEquiv K V ((v*A).col ()) (X *ᵥ y)=Q z (dB u *ᵥ y) :=
      actual_border_arc_kernel_first143 F X N e he (by simpa only [hF0] using hMax)
        (fun t ht => by rw [hcol]; exact hLift t ht x) s (dB u) (v*A)
        (by rwa [hF0]) hN1 (Q z) hL y (by rwa [hF0])
    rw [hNm,Submodule.factor_mk]
    exact (hRead u z _ hz').symm
  refine ⟨Q,dZ,hQ,hRead,hCompat,?_⟩
  exact higher_actual_motion_charge142 _ _ _ _ _ _ _ _ hν
    (Submodule.finrank_mono hPZ) hSplit hRank
    (higher_flag_motion_quotient_budget142 _ _ hPZ dP dZ hCompat)

#print axioms higher_charge_of_realized_word_readout554
end
end RectangularH3.Projective.MotionLift
