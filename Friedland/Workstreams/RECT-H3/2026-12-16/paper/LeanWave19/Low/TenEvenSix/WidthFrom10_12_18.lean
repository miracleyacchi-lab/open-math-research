import FirstAxis10Filtered
import ShortSeed10_12_18FinalCached

/-!
Width two propagation, discharging every exceptional step in this gap/parity
class by the single verified integer-grid seed. The arithmetic reflection is
only a membership statement, not a numerical extrapolation of the rank.
-/
namespace RectangularH3.SubmissionWave18.ShortBands
open SubmissionWave15

private theorem route_10_12_18 :
    residual10.all (fun j => decide (j.1%2=0 → j.2=6 → j.1=12)) = true := by decide +kernel

theorem band_10_12_18 {b : ℕ} (hb : 10 ≤ b) (hp : b%2=0) :
    GridSpan 10 b (b+6) (expected 10 b (b+6)) := by
  have hs : Strict 10 b (b+6) :=
    ShortPlateau.short_strict_of_gap (by decide) hb (by decide) (by decide)
  apply short10_filtered hs (by unfold L; omega)
  intro w _ hw hm
  have hd := of_decide_eq_true (List.all_eq_true.mp route_10_12_18 _ hm)
  have he : w=12 := hd (hw.trans hp) (by omega)
  rw [he, Nat.add_sub_cancel_left]
  exact QuotientBinary.seed_10_12_18


def remaining_10_12_18 := residual10.filter (fun p => decide (p≠(12,6)))

theorem residual_10_12_18_iff :
    (∀ b u, (b,u) ∈ residual10 → GridSpan 10 b (b+u) (expected 10 b (b+u))) ↔
    (∀ b u, (b,u) ∈ remaining_10_12_18 → GridSpan 10 b (b+u) (expected 10 b (b+u))) := by
  constructor
  · exact fun h b u hm => h b u (List.mem_filter.mp hm).1
  · intro h b u hm
    by_cases he : (b,u)=(12,6)
    · rcases Prod.mk.inj he with ⟨rfl,rfl⟩
      exact QuotientBinary.seed_10_12_18
    · exact h b u (List.mem_filter.mpr ⟨hm,decide_eq_true he⟩)

#print axioms residual_10_12_18_iff
#print axioms band_10_12_18
end RectangularH3.SubmissionWave18.ShortBands
