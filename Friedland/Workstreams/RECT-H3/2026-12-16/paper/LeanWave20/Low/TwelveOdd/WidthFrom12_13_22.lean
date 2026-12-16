import FirstAxis12Filtered
import ShortPencil12

/-!
Width two propagation, discharging every exceptional step in this gap/parity
class by the single verified integer-grid seed. The arithmetic reflection is
only a membership statement, not a numerical extrapolation of the rank.
-/
namespace RectangularH3.SubmissionWave18.ShortBands
open SubmissionWave15

private theorem route_12_13_22 :
    residual12.all (fun j => decide (j.1%2=1 → j.2=9 → j.1=13)) = true := by decide +kernel

theorem band_12_13_22 {b : ℕ} (hb : 12 ≤ b) (hp : b%2=1) :
    GridSpan 12 b (b+9) (expected 12 b (b+9)) := by
  have hs : Strict 12 b (b+9) :=
    ShortPlateau.short_strict_of_gap (by decide) hb (by decide) (by decide)
  apply short12_filtered hs (by unfold L; omega)
  intro w _ hw hm
  have hd := of_decide_eq_true (List.all_eq_true.mp route_12_13_22 _ hm)
  have he : w=13 := hd (hw.trans hp) (by omega)
  rw [he, Nat.add_sub_cancel_left]
  exact QuotientBinary.seed_12_13_22


def remaining_12_13_22 := residual12.filter (fun p => decide (p≠(13,9)))

theorem residual_12_13_22_iff :
    (∀ b u, (b,u) ∈ residual12 → GridSpan 12 b (b+u) (expected 12 b (b+u))) ↔
    (∀ b u, (b,u) ∈ remaining_12_13_22 → GridSpan 12 b (b+u) (expected 12 b (b+u))) := by
  constructor
  · exact fun h b u hm => h b u (List.mem_filter.mp hm).1
  · intro h b u hm
    by_cases he : (b,u)=(13,9)
    · rcases Prod.mk.inj he with ⟨rfl,rfl⟩
      exact QuotientBinary.seed_12_13_22
    · exact h b u (List.mem_filter.mpr ⟨hm,decide_eq_true he⟩)

#print axioms residual_12_13_22_iff
#print axioms band_12_13_22
end RectangularH3.SubmissionWave18.ShortBands
