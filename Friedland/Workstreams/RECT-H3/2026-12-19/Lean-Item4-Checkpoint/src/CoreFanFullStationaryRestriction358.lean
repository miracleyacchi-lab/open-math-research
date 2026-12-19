import CoreFanContactMotion340

namespace RectangularH3.Projective.MotionLift
open Matrix Polynomial LinearMap Module
noncomputable section
variable {K V A C : Type*} [Field K] [Infinite K]
    [Fintype V] [Fintype A] [Fintype C]

/-- The fixed pair test applied to a moving full-support conormal has its
literal maximal rank on a common regular open. At a stationary label, the
first support derivative of any G in its contact intersection is therefore
annihilated on the original tangency complement. This uses the same curve,
not an independently chosen moving member of the contact intersection. -/
theorem stationary_pair_restriction358
    (Q : Matrix A V K) (T : Matrix V C K[X]) (S : Matrix V V K)
    (e : K[X]) (he : e.eval 0≠0) (d : K)
    (hT : pCoeff 1 T=d • atParam T 0 + S*atParam T 0)
    (hMax : ∀ t, e.eval t≠0 → (Q*atParam T t).rank≤(Q*atParam T 0).rank)
    (u : C → K) (hQ : (Q*atParam T 0) *ᵥ u=0) :
    Q *ᵥ (S *ᵥ (atParam T 0 *ᵥ u)) ∈ LinearMap.range (Q*atParam T 0).mulVecLin := by
  let F := Q.map Polynomial.C*T
  have hF (t : K) : atParam F t=Q*atParam T t := by
    rw [show F=Q.map Polynomial.C*T from rfl,atParam_mul,atParam_const]
  have hF1 : pCoeff 1 F=Q*pCoeff 1 T := by
    rw [show F=Q.map Polynomial.C*T from rfl,pCoeff_mul_one]
    have hq₁ : pCoeff 1 (Q.map Polynomial.C)=0 := by ext i j; simp [pCoeff]
    have hq₀ : pCoeff 0 (Q.map Polynomial.C)=Q := by
      rw [coeff_zero_matrix132,atParam_const]
    rw [hq₁,hq₀,Matrix.zero_mul,zero_add]
  have hh := RectangularH3.FortyEight.SmallWide.ContactMotion340.polynomial_first_coeff_maps_relations132
    F e he (fun t ht => by rw [hF,hF]; exact hMax t ht)
  have hu : u ∈ LinearMap.ker (atParam F 0).mulVecLin := by
    rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,hF]
    exact hQ
  have hc := hh hu
  rw [Submodule.mem_comap,Matrix.mulVecLin_apply,hF,hF1,hT,Matrix.mul_add,Matrix.mul_smul,
    Matrix.add_mulVec,Matrix.smul_mulVec,hQ,smul_zero,zero_add,← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec] at hc
  exact hc

/-- Dual form used in the stationary full-support shadow step. -/
theorem stationary_pair_restriction_dual358
    (Q : Matrix A V K) (T : Matrix V C K[X]) (S : Matrix V V K)
    (e : K[X]) (he : e.eval 0≠0) (d : K)
    (hT : pCoeff 1 T=d • atParam T 0 + S*atParam T 0)
    (hMax : ∀ t, e.eval t≠0 → (Q*atParam T t).rank≤(Q*atParam T 0).rank)
    (u : C → K) (hQ : (Q*atParam T 0) *ᵥ u=0)
    (ℓ : Module.Dual K (A → K))
    (hl : ℓ ∈ (LinearMap.range (Q*atParam T 0).mulVecLin).dualAnnihilator) :
    ℓ (Q *ᵥ (S *ᵥ (atParam T 0 *ᵥ u)))=0 :=
  (Submodule.mem_dualAnnihilator ℓ).mp hl _
    (stationary_pair_restriction358 Q T S e he d hT hMax u hQ)

#print axioms stationary_pair_restriction358
#print axioms stationary_pair_restriction_dual358
end
end RectangularH3.Projective.MotionLift
