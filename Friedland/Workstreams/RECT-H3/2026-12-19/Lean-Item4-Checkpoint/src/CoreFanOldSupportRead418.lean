import CoreFanContactArcUpper407

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module RectangularH3.Projective
noncomputable section

/-- The constant original support coefficients give exact kernel
sections along the same conormal curve. Their physical normal derivative
is the prescribed readout: denominator differentiation vanishes. -/
theorem contact_old_support_read418 {I J K P S : Type*} [Fintype K] [Fintype J]
    [AddCommGroup P] [Module ℂ P] [AddCommGroup S] [Module ℂ S]
    (Z : Submodule ℂ (J → ℂ)) (e : P →ₗ[ℂ] Z)
    (read : (J → ℂ) →ₗ[ℂ] Module.Dual ℂ S) (hRead : Z≤ker read)
    (f : P →ₗ[ℂ] Module.Dual ℂ S)
    (M : Matrix I J (Polynomial ℂ)) (N : Matrix J K (Polynomial ℂ))
    (D : Matrix J K ℂ) (d : ℂ)
    (hN : M*N=0) (h1 : pCoeff 1 N=d • atParam N 0+D)
    (hLift : ∀ x : P, ∃ u : K → ℂ, atParam N 0 *ᵥ u=(e x).val ∧ read (D *ᵥ u)=f x) :
    ∀ x : P, ∃ V : Matrix J Unit (Polynomial ℂ), (atParam V 0).col ()=(e x).val ∧
      M*V=0 ∧ read ((pCoeff 1 V).col ())=f x := by
  classical
  intro x
  obtain ⟨u,h0,hu⟩ := hLift x
  let C : Matrix K Unit ℂ := Matrix.of fun k _ => u k
  let V := N*C.map Polynomial.C
  have hV0 : (atParam V 0).col ()=(e x).val := by
    rw [show V=N*C.map Polynomial.C from rfl,atParam_mul,atParam_const]
    exact h0
  have hc : pCoeff 1 (C.map Polynomial.C)=0 := by ext i j; simp [pCoeff]
  have hz : pCoeff 0 (C.map Polynomial.C)=C := by rw [coeff_zero_matrix132,atParam_const]
  have hV1 : (pCoeff 1 V).col ()=d • (e x).val+D *ᵥ u := by
    rw [show V=N*C.map Polynomial.C from rfl,pCoeff_mul_one,hc,hz,Matrix.mul_zero,add_zero,
      h1,Matrix.add_mul,Matrix.smul_mul]
    exact congrArg (fun w => d • w + D *ᵥ u) h0
  have hread : read (e x).val=0 := LinearMap.mem_ker.mp (hRead (e x).property)
  refine ⟨V,hV0,?_,?_⟩
  · rw [show V=N*C.map Polynomial.C from rfl,← Matrix.mul_assoc,hN,Matrix.zero_mul]
  · rw [hV1,map_add,map_smul,hread,smul_zero,zero_add,hu]

#print axioms contact_old_support_read418
end
end RectangularH3.FortyEight.SmallWide
