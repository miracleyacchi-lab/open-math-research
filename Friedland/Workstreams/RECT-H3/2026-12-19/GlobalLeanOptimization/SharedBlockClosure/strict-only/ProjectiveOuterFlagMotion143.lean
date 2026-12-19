import HigherSameRealizedCharge143
namespace RectangularH3.Projective
open Matrix LinearMap Module Polynomial
noncomputable section
variable {K I J V : Type*} [Field K] [Fintype I] [Fintype J] [Fintype V]
  [DecidableEq J] [DecidableEq V]

theorem actual_outer_polynomial_columns_same_base143
    (F : Matrix I J K[X]) (X : Matrix V J K) (e : K[X]) (he : e.eval 0 ≠ 0)
    (hF : ∀ t : K, e.eval t ≠ 0 → (atParam F t).rank ≤ (atParam F 0).rank)
    (hS : ∀ t : K, e.eval t ≠ 0 →
      finrank K ((LinearMap.ker (atParam F t).mulVecLin).map X.mulVecLin) ≤
      finrank K ((LinearMap.ker (atParam F 0).mulVecLin).map X.mulVecLin))
    (s : K) :
    let Z := ((LinearMap.ker (atParam F 0).mulVecLin).map X.mulVecLin).dualAnnihilator
    ∃ d : K[X], d.eval 0 ≠ 0 ∧ (∀ t : K, d.eval t ≠ 0 → e.eval t ≠ 0) ∧
      ∀ z : Z, ∃ (N : Matrix V Unit K[X]) (v : Matrix V Unit K),
        dotProductEquiv K V ((atParam N 0).col ())=z.val ∧
        pCoeff 1 N=s • atParam N 0+v ∧
        ∀ t : K, d.eval t ≠ 0 → dotProductEquiv K V ((atParam N t).col ()) ∈
          ((LinearMap.ker (atParam F t).mulVecLin).map X.mulVecLin).dualAnnihilator := by
  dsimp only
  obtain ⟨A,d,hd,hA⟩ := polynomial_actual_outer_frame143 F X e he hF hS
  refine ⟨d,hd,fun t ht => (hA t ht).1,fun z => ?_⟩
  let w := (dotProductEquiv K V).symm z.val
  have hw : dotProductEquiv K V w = z.val := (dotProductEquiv K V).apply_symm_apply _
  have hann : ∀ v ∈ (LinearMap.ker (atParam F 0).mulVecLin).map X.mulVecLin,
      w ⬝ᵥ v=0 := by
    intro v hv
    change dotProductEquiv K V w v=0
    rw [hw]
    exact (Submodule.mem_dualAnnihilator _).mp z.property v hv
  obtain ⟨u,hu⟩ := ((hA 0 hd).2 w).mpr hann
  let U : Matrix V Unit K := Matrix.of fun i _ => u i
  let N := A * U.map Polynomial.C
  have hN (t : K) : (atParam N t).col ()=(atParam A t).mulVecLin u := by
    rw [show atParam N t=atParam A t*U by simp [N,atParam_mul,atParam_const]]
    rfl
  refine ⟨N,pCoeff 1 N-s • atParam N 0,by rw [hN,hu,hw],by abel,fun t ht => ?_⟩
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro v hv
  change (atParam N t).col () ⬝ᵥ v=0
  rw [hN]
  exact ((hA t ht).2 _).mp (LinearMap.mem_range_self _ _) v hv


theorem actual_outer_columns_with_motion_readback143 [Infinite K]
    {U : Type*} [AddCommGroup U] [Module K U]
    (B : Matrix I J K) (X : Matrix V J K) (dB : U →ₗ[K] Matrix I J K)
    (F : U → Matrix I J K[X]) (e : U → K[X]) (s : U → K)
    (hzero : ∀ u, atParam (F u) 0 = B)
    (he : ∀ u, (e u).eval 0≠0)
    (hfirst : ∀ u, pCoeff 1 (F u)=s u • B+dB u)
    (hF : ∀ u t, (e u).eval t≠0 → (atParam (F u) t).rank≤B.rank)
    (hS : ∀ u t, (e u).eval t≠0 →
      finrank K ((LinearMap.ker (atParam (F u) t).mulVecLin).map X.mulVecLin) ≤
      finrank K ((LinearMap.ker B.mulVecLin).map X.mulVecLin)) :
    let Z := ((LinearMap.ker B.mulVecLin).map X.mulVecLin).dualAnnihilator
    ∃ dZ : U →ₗ[K] (Z →ₗ[K] Module.Dual K (V→K) ⧸ Z), ∀ u,
      ∃ guard : K[X], guard.eval 0≠0 ∧ (∀ t, guard.eval t≠0 → (e u).eval t≠0) ∧
      ∀ z : Z, ∃ (N : Matrix V Unit K[X]) (v : Matrix V Unit K),
        dotProductEquiv K V ((atParam N 0).col ())=z.val ∧
        pCoeff 1 N=s u • atParam N 0+v ∧
        dZ u z=Z.mkQ (dotProductEquiv K V (v.col ())) ∧
        ∀ t : K, guard.eval t≠0 → dotProductEquiv K V ((atParam N t).col ()) ∈
          ((LinearMap.ker (atParam (F u) t).mulVecLin).map X.mulVecLin).dualAnnihilator := by
  dsimp only
  let Z := ((LinearMap.ker B.mulVecLin).map X.mulVecLin).dualAnnihilator
  obtain ⟨Q,dZ,hQ,hRead⟩ := higher_true_border_linear_motion_on_kernel143 B.mulVecLin X.mulVecLin
    (Matrix.toLin'.toLinearMap.comp dB)
  refine ⟨dZ,fun u => ?_⟩
  have hF' : ∀ t, (e u).eval t≠0 → (atParam (F u) t).rank≤(atParam (F u) 0).rank := by
    rw [hzero]; exact hF u
  have hS' : ∀ t, (e u).eval t≠0 →
      finrank K ((LinearMap.ker (atParam (F u) t).mulVecLin).map X.mulVecLin) ≤
      finrank K ((LinearMap.ker (atParam (F u) 0).mulVecLin).map X.mulVecLin) := by
    rw [hzero]; exact hS u
  have h := actual_outer_polynomial_columns_same_base143 (F u) X (e u) (he u) hF' hS' (s u)
  dsimp only at h
  rw [hzero u] at h
  obtain ⟨g,hg,hge,hpath⟩ := h
  refine ⟨g,hg,hge,fun z => ?_⟩
  obtain ⟨N,v,hN,hv,hActual⟩ := hpath z
  refine ⟨N,v,hN,hv,?_,hActual⟩
  · apply hRead u z
    intro a ha
    have hL (a : J→K) : Q z (atParam (F u) 0 *ᵥ a) =
        dotProductEquiv K V ((atParam N 0).col ()) (X *ᵥ a) := by
      rw [hzero,hN]
      exact hQ z a
    have hMax (t : K) (ht : g.eval t≠0) :
        (atParam (F u) t).rank≤(atParam (F u) 0).rank := hF' t (hge t ht)
    have hFc : pCoeff 1 (F u)=s u • atParam (F u) 0+dB u := by rw [hzero]; exact hfirst u
    exact actual_border_arc_kernel_first143 (F u) X N g hg hMax hActual
      (s u) (dB u) v hFc hv (Q z) hL a (by rwa [hzero])

#print axioms actual_outer_columns_with_motion_readback143
#print axioms actual_outer_polynomial_columns_same_base143
end
end RectangularH3.Projective
