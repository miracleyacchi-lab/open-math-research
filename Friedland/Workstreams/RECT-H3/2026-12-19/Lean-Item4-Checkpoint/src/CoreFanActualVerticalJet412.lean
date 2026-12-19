import CoreFanContactLinearJet405
import CoreFanMotionBudget283

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module RectangularH3.Projective

/-- On the same vertical family, the literal support and enlarged contact
sections have identical jets modulo the enlarged flag. No rank
transversality between independently chosen flags is used. -/
theorem actual_vertical_jet_charge412 {I J U : Type*} [Fintype J]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (P Z : Submodule ℂ (J → ℂ)) (hPZ : P ≤ Z)
    (dP : U →ₗ[ℂ] (P →ₗ[ℂ] ((J → ℂ) ⧸ P)))
    (dZ : U →ₗ[ℂ] (Z →ₗ[ℂ] ((J → ℂ) ⧸ Z)))
    (hArc : ∀ u : U, ∃ A : Matrix I J (Polynomial ℂ),
      ker (atParam A 0).mulVecLin = Z ∧
      (∀ p : P, ∃ V : Matrix J Unit (Polynomial ℂ),
        (atParam V 0).col () = p.val ∧ A * V = 0 ∧
          dP u p = P.mkQ ((pCoeff 1 V).col ())) ∧
      (∀ z : Z, ∃ V : Matrix J Unit (Polynomial ℂ),
        (atParam V 0).col () = z.val ∧ A * V = 0 ∧
          dZ u z = Z.mkQ ((pCoeff 1 V).col ())))
    (ν r w c : ℕ) (hν : 0 < ν)
    (hSplit : finrank ℂ P = c ∨ finrank ℂ P = finrank ℂ Z)
    (hRank : finrank ℂ (range dP) + c * finrank ℂ P = ν + r * w) :
    1 + r * w ≤ finrank ℂ (range dZ) + c * finrank ℂ Z := by
  have hCompat (u : U) (p : P) :
      Submodule.factor hPZ (dP u p) = dZ u ⟨p.val,hPZ p.property⟩ := by
    obtain ⟨A,hA,hOld,hNew⟩ := hArc u
    obtain ⟨V,hV,hAV,hP⟩ := hOld p
    obtain ⟨W,hW,hAW,hZ⟩ := hNew ⟨p.val,hPZ p.property⟩
    have hSame : atParam V 0 = atParam W 0 := by
      apply Matrix.ext
      intro j x
      cases x
      exact congrFun (hV.trans hW.symm) j
    have ht := contact_kernel_jet_unique404 A V W hAV hAW hSame
    rw [hA] at ht
    rw [hP,hZ,Submodule.factor_mk]
    exact ht
  have hBudget := higher_flag_motion_quotient_budget142 P Z hPZ dP dZ hCompat
  exact higher_actual_motion_charge142 ν r w c _ _ _ _ hν
    (Submodule.finrank_mono hPZ) hSplit hRank hBudget

#print axioms actual_vertical_jet_charge412
end RectangularH3.FortyEight.SmallWide
