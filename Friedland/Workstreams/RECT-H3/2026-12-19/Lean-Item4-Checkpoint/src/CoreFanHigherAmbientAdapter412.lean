import CoreFanAmbientJointGuard374

/-! One denominator on the original marks and genuinely free complement
entries. In particular, changing physical witnesses does not require
choosing a new rational chart formula. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
noncomputable section

abbrev HigherAmbientVar412 (σ J Q : Type) := σ ⊕ ((J ⊕ Q) × Q)

def higherAmbientPoly412 {σ J Q : Type}
    (B : Matrix (J ⊕ Q) J (MvPolynomial σ ℂ)) :
    Matrix (J ⊕ Q) (J ⊕ Q) (MvPolynomial (HigherAmbientVar412 σ J Q) ℂ) :=
  fanQuotientBasis348 (B.map (rename Sum.inl)) (fun i j => X (.inr (i,j)))

theorem higherAmbientPoly_eval412 {σ J Q : Type}
    (B : Matrix (J ⊕ Q) J (MvPolynomial σ ℂ)) (u : HigherAmbientVar412 σ J Q → ℂ) :
    (higherAmbientPoly412 B).map (eval u) =
      fanQuotientBasis348 (B.map (eval (u ∘ Sum.inl))) (fun i j => u (.inr (i,j))) := by
  apply Matrix.ext
  intro i j
  cases j <;> simp [higherAmbientPoly412,fanQuotientBasis348,Matrix.map_apply,eval_rename]

theorem higherAmbient_readback412 {σ J Q : Type} [Fintype J] [Fintype Q]
    [DecidableEq J] [DecidableEq Q]
    (B : Matrix (J ⊕ Q) J (MvPolynomial σ ℂ)) (x : σ → ℂ)
    (M : Matrix Q (J ⊕ Q) ℂ) (hBi : Function.Injective (B.map (eval x)).mulVec)
    (hB : M*B.map (eval x)=0) (hM : Function.Surjective M.mulVec) :
    ∃ u : HigherAmbientVar412 σ J Q → ℂ, u ∘ Sum.inl = x ∧
      ((higherAmbientPoly412 B).map (eval u)).det≠0 ∧
      fanQuotientTail348 ((higherAmbientPoly412 B).map (eval u))⁻¹=M := by
  obtain ⟨C₀,hC⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hM
  let u : HigherAmbientVar412 σ J Q → ℂ := Sum.elim x (fun i => C₀ i.1 i.2)
  have hu : (higherAmbientPoly412 B).map (eval u) = fanQuotientBasis348 (B.map (eval x)) C₀ :=
    higherAmbientPoly_eval412 B u
  have hd := (fan_quotient_basis_unit350 _ C₀ M hBi hB hC).ne_zero
  refine ⟨u,rfl,hu.symm ▸ hd,?_⟩
  rw [hu]
  exact fan_quotient_chart_exact348 _ C₀ M hB hC hd

#print axioms higherAmbient_readback412
end
end RectangularH3.FortyEight.SmallWide
