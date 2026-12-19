import CoreFanMotionLift286

namespace RectangularH3.Projective.MotionLift
open Matrix LinearMap Module Polynomial
noncomputable section
variable {K I J V : Type*} [Field K] [Infinite K]
 [Fintype I] [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]

/-- Every base member of the true bordered annihilator is continued on
the original border arc itself, and its first coefficient satisfies the
actual differentiated border equation. -/
theorem genuine_border_member_derivative300
    (F : Matrix I J K[X]) (X : Matrix V J K)
    (e : K[X]) (he : e.eval 0 ≠ 0)
    (hF : ∀ t : K, e.eval t ≠ 0 → (atParam F t).rank ≤ (atParam F 0).rank)
    (hS : ∀ t : K, e.eval t ≠ 0 →
      finrank K ((LinearMap.ker (atParam F t).mulVecLin).map X.mulVecLin) ≤
      finrank K ((LinearMap.ker (atParam F 0).mulVecLin).map X.mulVecLin))
    (z : (V → K))
    (hz : dotProductEquiv K V z ∈
      ((LinearMap.ker (atParam F 0).mulVecLin).map X.mulVecLin).dualAnnihilator)
    (s : K) (dF : Matrix I J K) (hF1 : pCoeff 1 F = s • atParam F 0 + dF) :
    ∃ (d : K[X]) (N : Matrix V Unit K[X]) (v : Matrix V Unit K),
      d.eval 0 ≠ 0 ∧ (atParam N 0).col () = z ∧ pCoeff 1 N = s • atParam N 0 + v ∧
      (∀ t : K, d.eval t ≠ 0 → e.eval t ≠ 0 ∧
        dotProductEquiv K V ((atParam N t).col ()) ∈
          ((LinearMap.ker (atParam F t).mulVecLin).map X.mulVecLin).dualAnnihilator) ∧
      ∀ l : Module.Dual K (I → K),
        (∀ w : J → K, l (atParam F 0 *ᵥ w)=dotProductEquiv K V z (X *ᵥ w)) →
        ∀ w ∈ LinearMap.ker (atParam F 0).mulVecLin,
          dotProductEquiv K V (v.col ()) (X *ᵥ w)=l (dF *ᵥ w) := by
  obtain ⟨Z,d,hd,hZ⟩ := polynomial_actual_outer_frame143 F X e he hF hS
  obtain ⟨u,hu⟩ := ((hZ 0 hd).2 z).mpr ((Submodule.mem_dualAnnihilator _).mp hz)
  let A : Matrix V Unit K := Matrix.of fun i _ => u i
  let N := Z*A.map Polynomial.C
  let v := pCoeff 1 N-s • atParam N 0
  have hcol (t : K) : (atParam N t).col ()=(atParam Z t).mulVecLin u := by
    rw [show atParam N t=atParam Z t*A by simp [N,atParam_mul,atParam_const]]
    rfl
  have h0 : (atParam N 0).col ()=z := (hcol 0).trans hu
  have h1 : pCoeff 1 N=s • atParam N 0+v := by
    dsimp [v]
    abel
  have hArc (t : K) (ht : d.eval t≠0) :
      dotProductEquiv K V ((atParam N t).col ()) ∈
        ((LinearMap.ker (atParam F t).mulVecLin).map X.mulVecLin).dualAnnihilator := by
    apply (Submodule.mem_dualAnnihilator _).mpr
    rw [hcol]
    exact ((hZ t ht).2 _).mp (LinearMap.mem_range_self _ _)
  refine ⟨d,N,v,hd,h0,h1,fun t ht => ⟨(hZ t ht).1,hArc t ht⟩,fun l hl w hw => ?_⟩
  exact actual_border_arc_kernel_first143 F X N d hd
    (fun t ht => hF t (hZ t ht).1) hArc s dF v hF1 h1 l
    (fun y => by rw [h0]; exact hl y) w hw

#print axioms genuine_border_member_derivative300
end
end RectangularH3.Projective.MotionLift
