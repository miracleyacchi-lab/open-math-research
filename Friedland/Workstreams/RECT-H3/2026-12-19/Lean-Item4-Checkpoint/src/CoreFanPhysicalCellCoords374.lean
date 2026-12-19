import CoreFanPhysicalRecord323
import Mathlib.LinearAlgebra.Pi

/-! Coordinates of the literal shared record, with every off-diagonal
cross cell included once and no own radial cell. -/
namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module
noncomputable section
variable {I U V : Type*} [DecidableEq U] [DecidableEq V]

def PhysicalCell374 (first : I ↪ U) (second : I ↪ V) :=
  {x : U × V // (x.1 ∈ Set.range first ∨ x.2 ∈ Set.range second) ∧
    ∀ i, (first i,second i) ≠ x}

def physicalRecordCoords374 (first : I ↪ U) (second : I ↪ V) :
    physicalCellRecord323 first second ≃ₗ[ℂ] (PhysicalCell374 first second → ℂ) := by
  classical
  let Good (x : U × V) := (x.1 ∈ Set.range first ∨ x.2 ∈ Set.range second) ∧
    ∀ i, (first i,second i) ≠ x
  let put (f : PhysicalCell374 first second → ℂ) (u : U) (v : V) :=
    if h : Good (u,v) then f ⟨(u,v),h⟩ else 0
  refine
    { toFun := fun m x => m.val x.val.1 x.val.2
      invFun := fun f => ⟨put f,?_⟩
      left_inv := ?_
      right_inv := ?_
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  · constructor
    · intro u v hu hv
      exact dif_neg (fun h => h.1.elim hu hv)
    · intro i
      exact dif_neg (fun h => h.2 i rfl)
  ·
    intro m
    apply Subtype.ext
    funext u v
    change put (fun x => m.val x.val.1 x.val.2) u v = m.val u v
    by_cases hg : Good (u,v)
    · simp [put,hg]
    · rw [show put (fun x => m.val x.val.1 x.val.2) u v = 0 from dif_neg hg]
      by_cases hu : u ∈ Set.range first
      · have hbad : ¬ ∀ i, (first i, second i) ≠ (u,v) := fun h => hg ⟨.inl hu,h⟩
        push Not at hbad
        obtain ⟨i,hi⟩ := hbad
        rw [← (Prod.mk.inj hi).1,← (Prod.mk.inj hi).2]
        exact (m.property.2 i).symm
      · by_cases hv : v ∈ Set.range second
        · have hbad : ¬ ∀ i, (first i, second i) ≠ (u,v) := fun h => hg ⟨.inr hv,h⟩
          push Not at hbad
          obtain ⟨i,hi⟩ := hbad
          rw [← (Prod.mk.inj hi).1,← (Prod.mk.inj hi).2]
          exact (m.property.2 i).symm
        · exact (m.property.1 u v hu hv).symm
  ·
    intro f
    funext x
    exact dif_pos x.property

#print axioms physicalRecordCoords374
end
end RectangularH3.FortyEight.SmallWide
