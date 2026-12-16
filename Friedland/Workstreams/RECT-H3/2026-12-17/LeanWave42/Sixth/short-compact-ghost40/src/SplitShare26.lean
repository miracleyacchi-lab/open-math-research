import SplitSparse26
import SplitCore26

namespace RectangularH3.Split26
open Function
variable {I J K L R S A U B V C : Type*}
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
  [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [Fintype R] [Fintype S] [Fintype A] [Fintype U] [Fintype B] [Fintype V] [Fintype C]

/-- Both rectangular minors can be chosen nonzero simultaneously on the
actual shared parameter space. This is the only genericity argument in
the gluing theorem. No algebraic independence between the children is needed. -/
theorem realize_children
    (hL : Realized I J K R A B (C ⊕ S)) (hR : Realized I J L S U V (C ⊕ R)) :
    ∃ p : Par I J (K ⊕ L) (R ⊕ S) (A ⊕ U) (B ⊕ V) C → ℂ,
      At (p ∘ injLeft) ∧ At (p ∘ injRight) := by
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  exact ((generic injLeft hL).and (generic injRight hR)).nonempty

#print axioms realize_children
end RectangularH3.Split26
