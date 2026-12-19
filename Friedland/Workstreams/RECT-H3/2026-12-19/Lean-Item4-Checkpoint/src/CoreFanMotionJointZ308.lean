import CoreFanMotionJointArc307

namespace RectangularH3.FortyEight.SmallWide
open MvPolynomial Matrix LinearMap Module RectangularH3.Contact
open RectangularH3.Projective.MotionLift
noncomputable section

/-- On fixed pair coordinates, the projected readout stays fixed. The
joint rank guard then supplies the actual same-family Z derivative. -/
theorem fan_joint_z_derivative308 {I J L σ : Type*}
    [Fintype I] [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
    (A : Matrix I J (MvPolynomial σ ℂ)) (B : Matrix L J (MvPolynomial σ ℂ)) :
    ∃ g : MvPolynomial σ ℂ, g ≠ 0 ∧
      ∀ v : σ → Polynomial ℂ, (eval (fun i => (v i).eval 0) g) ≠ 0 →
      ∀ (F : Matrix I J (Polynomial ℂ)) (X : Matrix L J ℂ),
      (∀ t, atParam F t = A.map (eval (fun i => (v i).eval t))) →
      (∀ t, X = B.map (eval (fun i => (v i).eval t))) →
      ∀ z : L → ℂ,
      dotProductEquiv ℂ L z ∈
        ((LinearMap.ker (atParam F 0).mulVecLin).map X.mulVecLin).dualAnnihilator →
      ∀ (s : ℂ) (dF : Matrix I J ℂ), pCoeff 1 F=s • atParam F 0+dF →
      ∃ (d : Polynomial ℂ) (N : Matrix L Unit (Polynomial ℂ)) (w : Matrix L Unit ℂ),
        d.eval 0 ≠ 0 ∧ (atParam N 0).col ()=z ∧ pCoeff 1 N=s • atParam N 0+w ∧
        (∀ t, d.eval t ≠ 0 →
          dotProductEquiv ℂ L ((atParam N t).col ()) ∈
            ((LinearMap.ker (atParam F t).mulVecLin).map X.mulVecLin).dualAnnihilator) ∧
        ∀ l : Module.Dual ℂ (I → ℂ),
          (∀ u : J → ℂ, l (atParam F 0 *ᵥ u)=dotProductEquiv ℂ L z (X *ᵥ u)) →
          ∀ u ∈ LinearMap.ker (atParam F 0).mulVecLin,
            dotProductEquiv ℂ L (w.col ()) (X *ᵥ u)=l (dF *ᵥ u) := by
  obtain ⟨g,hg,hArc⟩ := fan_joint_rank_on_arc307 A B
  refine ⟨g,hg,fun v hv F X hF hX z hz s dF hF1 => ?_⟩
  obtain ⟨e,he,hRank⟩ := hArc v hv
  have hOrd (t : ℂ) (ht : e.eval t≠0) : (atParam F t).rank ≤ (atParam F 0).rank := by
    rw [hF t,hF 0]
    exact (hRank t ht).1.le
  have hProj (t : ℂ) (ht : e.eval t≠0) :
      finrank ℂ ((LinearMap.ker (atParam F t).mulVecLin).map X.mulVecLin) ≤
      finrank ℂ ((LinearMap.ker (atParam F 0).mulVecLin).map X.mulVecLin) := by
    have hh := (hRank t ht).2.le
    rwa [← hF t,← hF 0,← hX t,← hX 0] at hh
  obtain ⟨d,N,w,hd,h0,h1,hN,hFirst⟩ :=
    genuine_border_member_derivative300 F X e he hOrd hProj z hz s dF hF1
  exact ⟨d,N,w,hd,h0,h1,fun t ht => (hN t ht).2,hFirst⟩

#print axioms fan_joint_z_derivative308
end
end RectangularH3.FortyEight.SmallWide
