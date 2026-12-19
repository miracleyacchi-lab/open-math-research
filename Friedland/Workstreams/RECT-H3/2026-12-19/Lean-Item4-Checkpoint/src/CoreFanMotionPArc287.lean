import CoreFanMotionLift286

/-! Only the moving support plane needs explicit polynomial representatives
to derive a charge for the canonical bordered flag. -/
namespace RectangularH3.Projective.MotionLift
open Matrix LinearMap Module Polynomial
noncomputable section
variable {K I J V U : Type*} [Field K] [Infinite K]
  [Fintype I] [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]

theorem higher_charge_of_realized_support_arcs287
    (B : Matrix I J K) (X : Matrix V J K) (dB : U →ₗ[K] Matrix I J K)
    (P : Submodule K (Module.Dual K (V → K)))
    (hPZ : P≤((LinearMap.ker B.mulVecLin).map X.mulVecLin).dualAnnihilator)
    (dP : U →ₗ[K] (P →ₗ[K] Module.Dual K (V → K) ⧸ P))
    (hPaths : ∀ u : U, ∃ (F : Matrix I J K[X]) (e : K[X]) (s : K),
      e.eval 0≠0 ∧ atParam F 0=B ∧
      (∀ t : K, e.eval t≠0 → (atParam F t).rank≤B.rank) ∧
      pCoeff 1 F=s • B+dB u ∧
      (∀ p : P, ∃ (N : Matrix V Unit K[X]) (v : Matrix V Unit K),
        dotProductEquiv K V ((atParam N 0).col ())=p.val ∧
        pCoeff 1 N=s • atParam N 0+v ∧
        dP u p=P.mkQ (dotProductEquiv K V (v.col ())) ∧
        ∀ t : K, e.eval t≠0 → dotProductEquiv K V ((atParam N t).col ()) ∈
          ((LinearMap.ker (atParam F t).mulVecLin).map X.mulVecLin).dualAnnihilator))
    (ν r w c : ℕ) (hν : 0<ν)
    (hSplit : finrank K P=c ∨
      finrank K P=finrank K ((LinearMap.ker B.mulVecLin).map X.mulVecLin).dualAnnihilator)
    (hRank : finrank K (LinearMap.range dP)+c*finrank K P=ν+r*w) :
    let Z := ((LinearMap.ker B.mulVecLin).map X.mulVecLin).dualAnnihilator
    ∃ dZ : U →ₗ[K] (Z →ₗ[K] Module.Dual K (V → K) ⧸ Z),
      (∀ u p, Submodule.factor hPZ (dP u p)=dZ u ⟨p.val,hPZ p.property⟩) ∧
      1+r*w ≤ finrank K (LinearMap.range dZ)+c*finrank K Z := by
  apply higher_bordered_charge_from_literal_kernel_paths143 B.mulVecLin X.mulVecLin
    (Matrix.toLin'.toLinearMap.comp dB) P hPZ dP _ ν r w c hν hSplit hRank
  intro u p l hl
  obtain ⟨F,e,s,he,h0,hMax,hF,hPArc⟩ := hPaths u
  obtain ⟨N,v,hN0,hN1,hNm,hNa⟩ := hPArc p
  refine ⟨dotProductEquiv K V (v.col ()),hNm,fun x hx => ?_⟩
  have hMax' (t : K) (ht : e.eval t≠0) : (atParam F t).rank≤(atParam F 0).rank := by
    rw [h0]
    exact hMax t ht
  have hF' : pCoeff 1 F=s • atParam F 0+dB u := by rwa [h0]
  have hL (y : J → K) : l (atParam F 0 *ᵥ y)=
      dotProductEquiv K V ((atParam N 0).col ()) (X *ᵥ y) := by
    rw [h0,hN0]
    exact hl y
  exact actual_border_arc_kernel_first143 F X N e he hMax' hNa s
    (dB u) v hF' hN1 l hL x (by rwa [h0])

#print axioms higher_charge_of_realized_support_arcs287
end
end RectangularH3.Projective.MotionLift
