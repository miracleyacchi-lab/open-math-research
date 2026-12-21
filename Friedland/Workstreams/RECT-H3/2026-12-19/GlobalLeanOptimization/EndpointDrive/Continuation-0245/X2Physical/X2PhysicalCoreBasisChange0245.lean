import X2H0Card0134

namespace RectangularH3.X2
open LinearMap Submodule
open scoped BigOperators
variable {k B C Q Q' T S W W₁ WP WP₁ U UC I J : Type*} [Field k] [Fintype B]

/-- Physical (69) is linear in the actual basic coefficient vector at a
fixed mark. This lets us use a W′-adapted basis in the witness and the native
pivot basis in the raw polynomial matrix without changing the row span. -/
def primaryDifferenceLinear0245
    (D : LiteralDonor0134 k B (Q ⊕ T) I J) (h : B ⊕ (Q ⊕ T)) :
    (B → k) →ₗ[k] (I × J → k) where
  toFun w := primaryDifference0134 D h w
  map_add' x y := by
    funext u
    simp only [primaryDifference0134,Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a x := by
    funext u
    dsimp only [primaryDifference0134,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    simp only [mul_assoc]
    rw [← Finset.mul_sum,mul_assoc]

private theorem primary_span_basis_change_le_0245
    (D : LiteralDonor0134 k B (Q ⊕ T) I J)
    (w : W → B → k) (ws : WP → B → k) (u : W₁ → B → k) (us : WP₁ → B → k)
    (hW : Submodule.span k (Set.range w) ≤ Submodule.span k (Set.range u))
    (hS : Submodule.span k (Set.range ws) ≤ Submodule.span k (Set.range us)) :
    Submodule.span k (Set.range (primaryColumn0134 D w ws)) ≤
      Submodule.span k (Set.range (primaryColumn0134 D u us)) := by
  let H := Submodule.span k (Set.range (primaryColumn0134 D u us))
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  cases a with
  | basicOrd b => exact Submodule.subset_span ⟨.basicOrd b,rfl⟩
  | specialOrd t => exact Submodule.subset_span ⟨.specialOrd t,rfl⟩
  | basicDiff b l =>
      let f := primaryDifferenceLinear0245 D (.inl b)
      have hf : (Submodule.span k (Set.range u)).map f ≤ H := by
        rw [Submodule.map_span]
        apply Submodule.span_le.mpr
        rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
        exact Submodule.subset_span ⟨.basicDiff b v,rfl⟩
      exact hf ⟨w l,hW (Submodule.subset_span ⟨l,rfl⟩),rfl⟩
  | specialDiff t l =>
      let f := primaryDifferenceLinear0245 D (.inr (.inr t))
      have hf : (Submodule.span k (Set.range us)).map f ≤ H := by
        rw [Submodule.map_span]
        apply Submodule.span_le.mpr
        rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
        exact Submodule.subset_span ⟨.specialDiff t v,rfl⟩
      exact hf ⟨ws l,hS (Submodule.subset_span ⟨l,rfl⟩),rfl⟩

theorem primary_span_basis_change_0245
    (D : LiteralDonor0134 k B (Q ⊕ T) I J)
    (w : W → B → k) (ws : WP → B → k) (u : W₁ → B → k) (us : WP₁ → B → k)
    (hW : Submodule.span k (Set.range w) = Submodule.span k (Set.range u))
    (hS : Submodule.span k (Set.range ws) = Submodule.span k (Set.range us)) :
    Submodule.span k (Set.range (primaryColumn0134 D w ws)) =
      Submodule.span k (Set.range (primaryColumn0134 D u us)) :=
  le_antisymm (primary_span_basis_change_le_0245 D w ws u us hW.le hS.le)
    (primary_span_basis_change_le_0245 D u us w ws hW.symm.le hS.symm.le)

variable [Fintype C]

theorem core_span_basis_change_0245
    (D : LiteralDonor0134 k B (Q ⊕ T) I J) (D' : LiteralDonor0134 k C (Q' ⊕ S) I J)
    (w : W → B → k) (ws : WP → B → k) (u : W₁ → B → k) (us : WP₁ → B → k)
    (s₀ : k) (v : U → C → k) (vc : UC → C → k)
    (hW : Submodule.span k (Set.range w) = Submodule.span k (Set.range u))
    (hS : Submodule.span k (Set.range ws) = Submodule.span k (Set.range us)) :
    Submodule.span k (Set.range (literalCoreColumn0134 D D' w ws s₀ v vc)) =
      Submodule.span k (Set.range (literalCoreColumn0134 D D' u us s₀ v vc)) := by
  have he (x : W → B → k) (xs : WP → B → k) :
      literalCoreColumn0134 D D' x xs s₀ v vc =
        Sum.elim (primaryColumn0134 D x xs) (secondaryColumn0134 D' s₀ v vc) := by
    funext l
    cases l <;> rfl
  have hf (x : W₁ → B → k) (xs : WP₁ → B → k) :
      literalCoreColumn0134 D D' x xs s₀ v vc =
        Sum.elim (primaryColumn0134 D x xs) (secondaryColumn0134 D' s₀ v vc) := by
    funext l
    cases l <;> rfl
  rw [he,hf]
  rw [Set.Sum.elim_range,Set.Sum.elim_range,Submodule.span_union,Submodule.span_union,
    primary_span_basis_change_0245 D w ws u us hW hS]

end RectangularH3.X2
#print axioms RectangularH3.X2.core_span_basis_change_0245
