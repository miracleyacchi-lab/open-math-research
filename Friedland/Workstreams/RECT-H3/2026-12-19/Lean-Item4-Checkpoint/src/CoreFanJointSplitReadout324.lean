import CoreFanJointSeedFromReadout323
import CoreFanIntrinsicJac322

/-! Specialize the Jacobian block argument to the physical split:
graph from the core alone, and the scalar record linear in the reserved
slots for a fixed core. This supplies the vertical derivatives
automatically on the same literal chart. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial RectangularH3.Contact
noncomputable section

def fanSplitReadout324 {σ ν γ δ : Type*}
    (g : (σ → ℂ) → (γ → ℂ))
    (S : (σ → ℂ) → (ν → ℂ) →ₗ[ℂ] (δ → ℂ))
    (x : σ ⊕ ν → ℂ) : γ ⊕ δ → ℂ :=
  Sum.elim (g (x ∘ Sum.inl)) (S (x ∘ Sum.inl) (x ∘ Sum.inr))

private theorem linear_partial324 {ν δ : Type*} [DecidableEq ν]
    (S : (ν → ℂ) →ₗ[ℂ] (δ → ℂ)) (u : ν → ℂ) (i : δ) (j : ν) :
    HasDerivAt (fun t => S (Function.update u j t) i) (S (Pi.single j 1) i) (u j) := by
  have he (t : ℂ) : Function.update u j t = u + (t-u j) • Pi.single j 1 := by
    funext l
    by_cases h : l = j
    · subst l; simp
    · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]
  simp_rw [he, map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have h := (((hasDerivAt_id' (u j)).sub_const (u j)).mul_const
    (S (Pi.single j 1) i)).const_add (S u i)
  simpa only [one_mul] using h

theorem fan_split_rational_record_seed324 {σ ν γ δ : Type*}
    [Fintype σ] [Fintype ν] [Fintype γ] [Fintype δ] [DecidableEq σ] [DecidableEq ν]
    (D : MvPolynomial (σ ⊕ ν) ℂ)
    (N : γ ⊕ δ → MvPolynomial (σ ⊕ ν) ℂ)
    (g : (σ → ℂ) → (γ → ℂ)) (S : (σ → ℂ) → (ν → ℂ) →ₗ[ℂ] (δ → ℂ))
    (x : σ ⊕ ν → ℂ) (hD : eval x D ≠ 0)
    (he : ∀ z, eval z D ≠ 0 → ∀ i, fanSplitReadout324 g S z i = eval z (N i) / eval z D)
    (G : Matrix γ σ ℂ) (hG : Function.Surjective G.mulVec)
    (hS : Function.Surjective (S (x ∘ Sum.inl)))
    (hCore : ∀ i j, HasDerivAt
      (fun t => g (Function.update (x ∘ Sum.inl) j t) i) (G i j) (x (.inl j))) :
    Function.Surjective (fanRecordJac286 D N x).mulVec := by
  classical
  let V := (S (x ∘ Sum.inl)).toMatrix'
  have hV : Function.Surjective V.mulVec := by
    intro y
    obtain ⟨u,hu⟩ := hS y
    exact ⟨u,(LinearMap.toMatrix'_mulVec _ _).trans hu⟩
  have hl (j : σ) (t : ℂ) :
      Function.update x (.inl j) t ∘ Sum.inl = Function.update (x ∘ Sum.inl) j t := by
    funext i
    by_cases h : i = j <;> simp [h]
  have hr (j : ν) (t : ℂ) :
      Function.update x (.inr j) t ∘ Sum.inr = Function.update (x ∘ Sum.inr) j t := by
    funext i
    by_cases h : i = j <;> simp [h]
  have hz (j : ν) (t : ℂ) :
      Function.update x (.inr j) t ∘ Sum.inl = x ∘ Sum.inl := by
    funext i
    simp [Function.update_of_ne]
  apply fan_literal_joint_seed323 D N (fanSplitReadout324 g S) x hD he G V hG hV
  · intro i j
    simpa only [fanSplitReadout324,Sum.elim_inl,hl] using hCore i j
  · intro i j t
    simp only [fanSplitReadout324,Sum.elim_inl,hz]
  · intro i j
    simpa only [fanSplitReadout324,Sum.elim_inr,hz,hr,V,LinearMap.toMatrix'_apply,Function.comp_apply] using
      linear_partial324 (S (x ∘ Sum.inl)) (x ∘ Sum.inr) i j

#print axioms fan_split_rational_record_seed324
end
end RectangularH3.FortyEight.SmallWide
