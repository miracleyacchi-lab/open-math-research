import FortyEightActualContactWidth140
import FortyEightActualMixedJet139

namespace RectangularH3.FortyEight.Mixed
open Module
noncomputable section
variable {r a b c u : ℕ}

theorem mixed_tangent_width140 (z : Marks r a b c → ℂ) (T : TensorIndex a b c → ℂ)
    (l : Fin u → Fin r) (i : Fin u) :
    finrank ℂ (mixedTangentImage139 z T l i) = actualContactWidth140 z T (l i) := by
  let s : Fin 1 ↪ Fin r := ⟨fun _ => l i, fun _ _ _ => Subsingleton.elim _ _⟩
  exact selected_tangent_flag_width140 z T s 0

theorem sum_mixed_tangent_le140 (z : Marks r a b c → ℂ) (T : TensorIndex a b c → ℂ)
    (l : Fin u → Fin r) (hrad : LinearIndependent ℂ (fun i => radial (xAt z i) (yAt z i))) :
    (∑ i, finrank ℂ (mixedTangentImage139 z T l i)) ≤ u * (a + b - 2) := by
  calc
    _ ≤ ∑ i : Fin u, (a + b - 2) := Finset.sum_le_sum fun i _ => by
      rw [mixed_tangent_width140]
      obtain ⟨hx,hy⟩ := coordinates_nonzero_of_radial132 z hrad (l i)
      exact (Nat.le_add_right _ _).trans (actual_contact_width_add_contact_le140 z T (l i) hx hy)
    _ = _ := by simp

#print axioms sum_mixed_tangent_le140
end
end RectangularH3.FortyEight.Mixed
