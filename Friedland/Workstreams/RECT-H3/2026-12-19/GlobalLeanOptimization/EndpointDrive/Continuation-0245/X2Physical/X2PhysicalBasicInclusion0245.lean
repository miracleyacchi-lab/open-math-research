import X2PairBanksReadback0134

namespace RectangularH3.X2
open LinearMap Module
variable {k B T : Type*} [Field k]

/-- The actual basic-label inclusion in the full coefficient space of
the same donor, with supplementary and star coordinates zero. -/
def basicInclusion0245 : (B → k) →ₗ[k] (B ⊕ T → k) where
  toFun f := Sum.elim f (fun _ => 0)
  map_add' x y := by funext a; cases a <;> simp
  map_smul' r x := by funext a; cases a <;> simp

theorem basic_inclusion_injective_0245 :
    Function.Injective (basicInclusion0245 (k:=k) (B:=B) (T:=T)) := by
  intro x y h
  funext l
  exact congrFun h (.inl l)

@[simp] theorem basic_inclusion_other_0245
    (x : B → k) (t : T) : basicInclusion0245 x (.inr t) = 0 := rfl

theorem diagonal_commutes_basic_inclusion_0245 (d : B ⊕ T → k) :
    (coordinateDiagonal d).comp basicInclusion0245 =
      basicInclusion0245.comp (coordinateDiagonal (d ∘ Sum.inl)) := by
  ext x a
  cases a with
  | inl b => rfl
  | inr t =>
    change d (.inr t) * 0 = 0
    exact mul_zero _

theorem diagonal_commutes_basic_subspace_0245 (d : B ⊕ T → k)
    (W : Submodule k (B → k)) :
    ((W.map basicInclusion0245).map (coordinateDiagonal d)) =
      (W.map (coordinateDiagonal (d ∘ Sum.inl))).map basicInclusion0245 := by
  rw [← Submodule.map_comp,← Submodule.map_comp,diagonal_commutes_basic_inclusion_0245]

theorem basic_inclusion_preserves_rank_0245 [FiniteDimensional k (B → k)]
    (W : Submodule k (B → k)) :
    finrank k (W.map (basicInclusion0245 (T:=T))) = finrank k W := by
  have hR : LinearMap.range ((basicInclusion0245 (T:=T)).comp W.subtype) =
      W.map (basicInclusion0245 (T:=T)) := by rw [LinearMap.range_comp,LinearMap.range_subtype]
  rw [←hR,LinearMap.finrank_range_of_inj
    (basic_inclusion_injective_0245.comp Subtype.val_injective)]

end RectangularH3.X2
#print axioms RectangularH3.X2.diagonal_commutes_basic_subspace_0245
