import CoreFanOldSupportRead418
import CoreFanWordOuter419

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module RectangularH3.Projective
noncomputable section

/-- A single constant-column section of the old support works for
every contact-quotient pairing, not only for a particular test covector. -/
theorem actual_old_quotient_jet440 {J K I : Type*} [Fintype J] [Fintype K]
    (R S : Submodule ℂ (J → ℂ)) (T D : Matrix J K ℂ)
    (f : (range T.mulVecLin) →ₗ[ℂ] Module.Dual ℂ (S.map R.mkQ))
    (M : Matrix I J (Polynomial ℂ)) (N : Matrix J K (Polynomial ℂ)) (d : ℂ)
    (hN : M*N=0) (h0 : atParam N 0=T) (h1 : pCoeff 1 N=d • T+D)
    (hInit : ∀ p : range T.mulVecLin, ∀ s : S, p.val ⬝ᵥ s.val=0)
    (hD : ∀ u (s : S), (D *ᵥ u) ⬝ᵥ s.val=f (T.mulVecLin.rangeRestrict u)
      ⟨R.mkQ s.val, Submodule.mem_map_of_mem s.property⟩) :
    ∀ p : range T.mulVecLin, ∃ V : Matrix J Unit (Polynomial ℂ),
      (atParam V 0).col ()=p.val ∧ M*V=0 ∧
      ∀ s : S, (pCoeff 1 V).col () ⬝ᵥ s.val=f p ⟨R.mkQ s.val,Submodule.mem_map_of_mem s.property⟩ := by
  classical
  intro p
  obtain ⟨u,hu⟩ := p.property
  let C : Matrix K Unit ℂ := Matrix.of fun k _ => u k
  let V := N*C.map Polynomial.C
  have hSeed : (atParam V 0).col ()=p.val := by
    rw [show V=N*C.map Polynomial.C from rfl,atParam_mul,atParam_const,h0]
    exact hu
  have hc : pCoeff 1 (C.map Polynomial.C)=0 := by ext i j; simp [pCoeff]
  have hz : pCoeff 0 (C.map Polynomial.C)=C := by rw [coeff_zero_matrix132,atParam_const]
  have hV1 : (pCoeff 1 V).col ()=d • p.val+D *ᵥ u := by
    rw [show V=N*C.map Polynomial.C from rfl,pCoeff_mul_one,hc,hz,Matrix.mul_zero,add_zero,
      h1,Matrix.add_mul,Matrix.smul_mul]
    exact congrArg (fun w => d • w+D *ᵥ u) hu
  refine ⟨V,hSeed,?_ ,?_⟩
  · rw [show V=N*C.map Polynomial.C from rfl,← Matrix.mul_assoc,hN,Matrix.zero_mul]
  · intro s
    have hp : T.mulVecLin.rangeRestrict u=p := Subtype.ext hu
    rw [hV1,add_dotProduct,smul_dotProduct,hInit,smul_zero,zero_add,hD,hp]

#print axioms actual_old_quotient_jet440
end
end RectangularH3.FortyEight.SmallWide
