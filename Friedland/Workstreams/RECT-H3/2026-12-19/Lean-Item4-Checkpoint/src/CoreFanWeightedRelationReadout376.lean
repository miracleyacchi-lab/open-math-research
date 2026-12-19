import CoreFanWeightedActualRelation372

/-! The relation matrix's polynomial kernel is exactly the simultaneous
physical border equations plus the scalar equality in the unquotiented
pair-tangent space. Read it out on the same literal mark parameters. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap
open scoped Matrix BigOperators
noncomputable section
variable {a b c r : ℕ} {σ T : Type*} [Fintype T] [DecidableEq T]

theorem fan_weighted_relation_top376
    (e : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (t : T → Fin r) (x : σ → ℂ) (u : FanRelCols372 T a b c r → ℂ)
    (i : T) (k : Row302 a b c) :
    (((fanWeightedActualRel372 e f t).map (eval x)) *ᵥ u) (.inl (i,k)) =
      (((extendedBorder308 e f (t i)).map (eval x)) *ᵥ (fun j => u (.inl (i,j)))) k := by
  classical
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,
    fanWeightedActualRel372,Matrix.of_apply,Matrix.map_apply,apply_ite (eval x),map_zero,zero_mul,
    ite_mul,Finset.sum_const_zero,add_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem fan_weighted_relation_bottom376
    (e : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (t : T → Fin r) (x : σ → ℂ) (u : FanRelCols372 T a b c r → ℂ)
    (p : Fin a × Fin b) :
    (((fanWeightedActualRel372 e f t).map (eval x)) *ᵥ u) (.inr p) =
      ((∑ i : T, ((contactImagePoly300 (c:=c) (t i)).map (eval (x ∘ e))) *ᵥ
        (fun j => u (.inl (i,j)))) + ∑ j : Fin r, u (.inr j) • literalRadial302 (x ∘ e) j) p := by
  classical
  simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,
    fanWeightedActualRel372,Matrix.map_apply,eval_rename,literalRadial302,literalMarkOf294,
    Finset.sum_apply,mul_comm]

theorem fan_weighted_relation_kernel376
    (e : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (t : T → Fin r) (x : σ → ℂ) (u : FanRelCols372 T a b c r → ℂ) :
    ((fanWeightedActualRel372 e f t).map (eval x)) *ᵥ u = 0 ↔
      (∀ i : T, ((extendedBorder308 e f (t i)).map (eval x)) *ᵥ
        (fun j => u (.inl (i,j)))=0) ∧
      ((∑ i : T, ((contactImagePoly300 (c:=c) (t i)).map (eval (x ∘ e))) *ᵥ
        (fun j => u (.inl (i,j)))) + ∑ j : Fin r, u (.inr j) • literalRadial302 (x ∘ e) j)=0 := by
  constructor
  · intro h
    refine ⟨fun i => funext fun k => ?_,funext fun p => ?_⟩
    · rw [← fan_weighted_relation_top376 e f t x u i k,h]; rfl
    · rw [← fan_weighted_relation_bottom376 e f t x u p,h]; rfl
  · intro ⟨h₁,h₂⟩
    funext p
    rcases p with ⟨i,k⟩ | p
    · rw [fan_weighted_relation_top376 e f t x u i k,h₁]; rfl
    · rw [fan_weighted_relation_bottom376 e f t x u p]
      exact congrFun h₂ p

#print axioms fan_weighted_relation_top376
#print axioms fan_weighted_relation_bottom376
#print axioms fan_weighted_relation_kernel376
end
end RectangularH3.FortyEight.SmallWide
