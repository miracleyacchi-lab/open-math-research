import CoreFanRecordStrictJac303
import CoreFanRecordPartial286
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Ordinary partial derivatives along the very same physical chart
give its full strict derivative columns. For a graph/scalar readout
there is no need to constrain the remaining core-to-scalar block. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap
noncomputable section

theorem fan_joint_summand_blocks320 {σ ν γ δ : Type*}
    [Fintype σ] [Fintype ν] [Fintype γ] [Fintype δ]
    (J : Matrix (γ ⊕ δ) (σ ⊕ ν) ℂ)
    (A : Matrix γ σ ℂ) (B : Matrix δ ν ℂ)
    (hA : Function.Surjective A.mulVec) (hB : Function.Surjective B.mulVec)
    (hg : ∀ i j, J (.inl i) (.inl j) = A i j)
    (hz : ∀ i j, J (.inl i) (.inr j) = 0)
    (hs : ∀ i j, J (.inr i) (.inr j) = B i j) :
    Function.Surjective J.mulVec := by
  intro y
  obtain ⟨u,hu⟩ := hA (y ∘ Sum.inl)
  let C : Matrix δ σ ℂ := Matrix.of fun i j => J (.inr i) (.inl j)
  obtain ⟨v,hv⟩ := hB (y ∘ Sum.inr - C *ᵥ u)
  refine ⟨Sum.elim u v,funext fun i => ?_⟩
  rcases i with i | i
  · simpa only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      hg,hz,zero_mul,Finset.sum_const_zero,add_zero,Function.comp_apply] using congrFun hu i
  · simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,hs]
    have hvi := congrFun hv i
    change (B *ᵥ v) i = y (.inr i) - (C *ᵥ u) i at hvi
    change (C *ᵥ u) i + (B *ᵥ v) i = _
    rw [hvi]
    abel

theorem fan_joint_formal_seed320 {σ ν γ δ : Type*}
    [Fintype σ] [Fintype ν] [Fintype γ] [Fintype δ] [DecidableEq σ] [DecidableEq ν]
    (d : MvPolynomial (σ ⊕ ν) ℂ)
    (num : (γ ⊕ δ) → MvPolynomial (σ ⊕ ν) ℂ)
    (x : σ ⊕ ν → ℂ) (hd : MvPolynomial.eval x d ≠ 0)
    (G : Matrix γ σ ℂ) (S : Matrix δ ν ℂ)
    (hG : Function.Surjective G.mulVec) (hS : Function.Surjective S.mulVec)
    (hcore : ∀ i j, HasDerivAt (fun t =>
      MvPolynomial.eval (Function.update x (.inl j) t) (num (.inl i)) /
      MvPolynomial.eval (Function.update x (.inl j) t) d) (G i j) (x (.inl j)))
    (hzero : ∀ (i : γ) (j : ν), HasDerivAt (fun t =>
      MvPolynomial.eval (Function.update x (.inr j) t) (num (.inl i)) /
      MvPolynomial.eval (Function.update x (.inr j) t) d) 0 (x (.inr j)))
    (hreserve : ∀ i j, HasDerivAt (fun t =>
      MvPolynomial.eval (Function.update x (.inr j) t) (num (.inr i)) /
      MvPolynomial.eval (Function.update x (.inr j) t) d) (S i j) (x (.inr j))) :
    Function.Surjective (fanRecordJac286 d num x).mulVec := by
  apply fan_joint_summand_blocks320 (fanRecordJac286 d num x) G S hG hS
  · intro i j
    exact (fanRecordCoordinatePartial286 d num x (.inl j) (.inl i) hd).unique (hcore i j)
  · intro i j
    exact (fanRecordCoordinatePartial286 d num x (.inr j) (.inl i) hd).unique (hzero i j)
  · intro i j
    exact (fanRecordCoordinatePartial286 d num x (.inr j) (.inr i) hd).unique (hreserve i j)

#print axioms fan_joint_summand_blocks320
#print axioms fan_joint_formal_seed320
end
end RectangularH3.FortyEight.SmallWide
