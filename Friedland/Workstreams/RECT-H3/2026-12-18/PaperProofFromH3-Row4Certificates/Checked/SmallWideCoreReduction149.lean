import SmallWideCoreVariations149
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace RectangularH3.FortyEight.SmallWide
open Matrix Module
open scoped BigOperators
noncomputable section
variable {G : Type*} [Fintype G] [DecidableEq G]
variable {n q R : G → ℕ} {p k s : ℕ}

abbrev Unselected149 (p k : ℕ) := {i : Fin p // k ≤ i.val}

def unselectedRows149 (D : Blocks149 n q R p) (g : G) :
    Matrix (Unselected149 p k × Fin (n g)) (Fin (R g)) ℂ :=
  fun (i,u) l => D.x ⟨g,l⟩ i.val * D.y g l u

omit [Fintype G] [DecidableEq G] in
/-- Removing unselected vector equations by a row-chart kernel basis
as in core_fans.mjs. The certified scalar system acts only on the
remaining coordinate matrix, not on already-eliminated covectors. -/
theorem ordered_zero_of_reduced149 (D : Blocks149 n q R p) (g h : G)
    (J : (Fin s → ℂ) →ₗ[ℂ] LinearMap.ker (unselectedRows149 (k := k) D g).mulVecLin)
    (hJ : Function.Surjective J)
    (test : ∀ C : Fin (q h) → Fin s → ℂ,
      OrderedCotangent149 D k g h (fun l d => (J (C d)).val l) → C = 0)
    (B : Fin (R g) → Fin (q h) → ℂ) (hB : OrderedCotangent149 D k g h B) :
    B = 0 := by
  have hm (d : Fin (q h)) :
      (fun l => B l d) ∈ LinearMap.ker (unselectedRows149 (k := k) D g).mulVecLin := by
    apply LinearMap.mem_ker.mpr
    funext iu
    obtain ⟨i,u⟩ := iu
    exact hB.1 i.val i.property u d
  choose c hc using fun d => hJ ⟨fun l => B l d,hm d⟩
  have he : (fun l d => (J (c d)).val l) = B := by
    funext l d
    exact congrFun (congrArg Subtype.val (hc d)) l
  have hh := test c (by rw [he]; exact hB)
  rw [← he,hh]
  funext l d
  change (J 0).val l = 0
  rw [map_zero]
  rfl

#print axioms ordered_zero_of_reduced149
end
end RectangularH3.FortyEight.SmallWide
