import CoreFanPrescribedTangency426

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module RectangularH3.Projective.MotionLift
noncomputable section

/-- Realize every prescribed admissible conormal derivative by an actual
rational conormal curve on the original affine-mark locus. -/
theorem actual_prescribed_tangency_arc427 {a b c r : ℕ} (m : Mark293 a b c r)
    (T S : Matrix (Fin a × Fin b) (Fin c) ℂ)
    (hMax : ∀ n : Mark293 a b c r, (literalJac293 n).rank≤(literalJac293 m).rank)
    (hf : literalJac293 m *ᵥ (fun p => T p.1 p.2)=0)
    (hRad : ∀ j l, ∑ p : Fin a × Fin b, m.x j p.1*m.y j p.2*S p l=0)
    (hCompat : ∀ j, dotProductEquiv ℂ (Fin a × Fin b) (S *ᵥ m.z j) ∈
      (contactImage132 (literalBorderFirst365 m T j)
        (literalBorderHess365 m T j) (literalPairMatrix362 m j).mulVecLin).dualAnnihilator) :
    ∃ (v : Mark293 a b c r) (N : Matrix (Fiber293 a b c) Unit (Polynomial ℂ)) (d : Polynomial ℂ),
      (∀ i, pairMotion362 v i∈ker (literalBorderFirst365 m T i)) ∧
      d.eval 0=1 ∧ pCoeff 0 N=(Matrix.of fun p _ => T p.1 p.2) ∧
      pCoeff 1 N=d.coeff 1 • (Matrix.of fun p _ => T p.1 p.2)+(Matrix.of fun p _ => S p.1 p.2) ∧
      ∀ t, d.eval t≠0 → literalJac293 (affineMarks357 m v t) *
        ((d.eval t)⁻¹ • atParam N t)=0 := by
  classical
  obtain ⟨v,hTang,hv⟩ := actual_prescribed_contact_tangency426 m T S hRad hCompat
  let C : Matrix (Fiber293 a b c) Unit ℂ := Matrix.of fun p _ => T p.1 p.2
  let E : Matrix (Fiber293 a b c) Unit ℂ := Matrix.of fun p _ => S p.1 p.2
  let F := literalJacArc357 m v
  have h0 : affineMarks357 m v 0=m := by cases m; simp [affineMarks357]
  have hF0 : atParam F 0=literalJac293 m := by
    rw [show F=literalJacArc357 m v from rfl,literal_jac_arc_at357,h0]
  have hf' : (atParam F 0)*C=0 := by
    rw [hF0]
    ext p u
    cases u
    exact congrFun hf p
  have hv' : pCoeff 1 F*C+atParam F 0*E=0 := by
    rw [hF0,show F=literalJacArc357 m v from rfl,literal_jac_arc_velocity357]
    ext p u
    cases u
    exact congrFun hv p
  obtain ⟨N,d,hd,hN0,hN1,hExact⟩ := genuine_polynomial_incidence_arc356 F C E
    (fun _ => True) (fun t _ => by rw [hF0,show F=literalJacArc357 m v from rfl,literal_jac_arc_at357]; exact hMax _)
    hf' hv'
  refine ⟨v,N,d,hTang,hd,hN0,hN1,?_⟩
  intro t ht
  rw [← literal_jac_arc_at357]
  exact hExact t trivial ht

#print axioms actual_prescribed_tangency_arc427
end
end RectangularH3.FortyEight.SmallWide
