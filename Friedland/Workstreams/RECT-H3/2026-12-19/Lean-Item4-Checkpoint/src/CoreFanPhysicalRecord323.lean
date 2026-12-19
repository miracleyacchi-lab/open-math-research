import CoreFanPhysicalLowCharge321
namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module
noncomputable section
variable {U V I : Type*} [DecidableEq U] [DecidableEq V]

/-- The literal cells of the record: union of selected rows and columns,
with the selected own radial diagonal removed. -/
def physicalCellRecord323 (first : I ↪ U) (second : I ↪ V) :
    Submodule ℂ (U → V → ℂ) where
  carrier := {w | (∀ u v, u ∉ Set.range first → v ∉ Set.range second → w u v = 0) ∧
    (∀ j, w (first j) (second j) = 0)}
  zero_mem' := ⟨fun _ _ _ _ => rfl, fun _ => rfl⟩
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨fun u v hu hv => by simp [hx u v hu hv, hy u v hu hv],
      fun j => by simp [hx' j,hy' j]⟩
  smul_mem' := by
    rintro b x ⟨hx,hx'⟩
    exact ⟨fun u v hu hv => by simp [hx u v hu hv], fun j => by simp [hx' j]⟩

theorem physical_cross_mem_record323 (first : I ↪ U) (second : I ↪ V)
    (S : Submodule ℂ (U → V → ℂ)) (i : I)
    (z : literalCrossDomain320 (first i) (second i) S) :
    literalCrossMap320 (first i) (second i) z.val ∈ physicalCellRecord323 first second := by
  constructor
  · intro u v hu hv
    have h1 : first i ≠ u := fun h => hu ⟨i,h⟩
    have h2 : second i ≠ v := fun h => hv ⟨i,h⟩
    simp [literalCrossMap320,h1,h2]
  · intro j
    classical
    by_cases e : i=j
    · subst j
      have h1 : z.val.1 (first i) = 0 := mem_ker.mp z.property.1.2
      have h2 : z.val.2 (second i) = 0 := mem_ker.mp z.property.2
      simp [literalCrossMap320,h1,h2]
    · have h1 : first i ≠ first j := fun h => e (first.injective h)
      have h2 : second i ≠ second j := fun h => e (second.injective h)
      simp [literalCrossMap320,h1,h2]

#print axioms physical_cross_mem_record323
end
end RectangularH3.FortyEight.SmallWide
