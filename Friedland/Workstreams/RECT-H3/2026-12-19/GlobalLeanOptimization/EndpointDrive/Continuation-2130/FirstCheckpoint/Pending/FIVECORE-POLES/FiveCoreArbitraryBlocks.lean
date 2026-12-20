import ContactOpen
import Lean.Elab.Tactic.Omega

namespace RectangularH3.FiveCorePoles
open MvPolynomial Matrix

/-- For any number of blocks, specialize all actual source-target equations
at one shared point. The chosen local witnesses may be different, but are
witnesses for polynomials in the same ordered mark variables. -/
theorem shared_block_cotangent_zero
    {σ G : Type*} [Fintype G] {I J : G → G → Type*}
    [∀ s t, Fintype (I s t)] [∀ s t, Fintype (J s t)]
    (E : ∀ s t, Matrix (I s t) (J s t) (MvPolynomial σ ℂ))
    (h : ∀ s t, ∃ z : σ → ℂ, Function.Surjective ((E s t).transpose.map (eval z)).mulVec) :
    ∃ z : σ → ℂ, ∀ v : ∀ s t, J s t → ℂ,
      (∀ s t, ((E s t).map (eval z)).mulVec (v s t) = 0) → v = 0 := by
  classical
  obtain ⟨z,hz⟩ := RectangularH3.Contact.simultaneous_surjective
    (I := fun p : G × G => J p.1 p.2) (J := fun p : G × G => I p.1 p.2)
    (fun p => (E p.1 p.2).transpose) (fun p => h p.1 p.2)
  refine ⟨z,?_⟩
  intro v hv
  funext s t
  obtain ⟨R,hR⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp (hz (s,t))
  have ht := congrArg Matrix.transpose hR
  rw [Matrix.transpose_mul, Matrix.transpose_one] at ht
  have hh : R.transpose * (E s t).map (eval z) = 1 := ht
  have hmul := congrArg (fun A : Matrix (J s t) (J s t) ℂ => A.mulVec (v s t)) hh
  rw [← Matrix.mulVec_mulVec, hv s t, Matrix.mulVec_zero, Matrix.one_mulVec] at hmul
  exact hmul.symm

/-- Exactly the A,B′ and B′,C packet counts of FIVECORE, with no mixed A/C. -/
theorem fivecore_block_counts {B H : ℕ} (h₂ : 2*B ≤ H) (h₃ : H ≤ 3*B) :
    ∃ a b c : ℕ, a+2*b+c=B ∧ 2*a+5*b+3*c=H ∧ (a=0 ∨ c=0) := by
  by_cases h : 2*H ≤ 5*B
  · exact ⟨5*B-2*H,H-2*B,0,by omega,by omega,Or.inr rfl⟩
  · exact ⟨0,3*B-H,2*H-5*B,by omega,by omega,Or.inl rfl⟩

#print axioms shared_block_cotangent_zero
#print axioms fivecore_block_counts
end RectangularH3.FiveCorePoles
