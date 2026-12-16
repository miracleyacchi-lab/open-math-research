import NarrowCheck27
import SplitGridBatch27
import MidSpareCritical
import MatchingCovers

/-! Direct specialization of the Wave 27 common plateau argument to
narrow b; only single-axis and spare gates are needed before the DAG. -/
namespace RectangularH3.SplitBatch27.Narrow
open Packet

theorem rank_eq (a b c : ℕ) : Atlas.rank a b c = expected a b c := by
  rw [expected,Nat.ceilDiv_eq_add_pred_div]; rfl

theorem easy_grid {a b c : ℕ} (h : Strict a b c) (he : easy a b c = true) :
    GridSpan a b c (expected a b c) := by
  simp only [easy,rank_eq,Bool.or_eq_true,Nat.ble_eq,or_assoc] at he
  rcases he with h₁|h₂|h₃
  · exact Multi.Spare.grid_slice h (Or.inl h₁)
  · exact Multi.Spare.grid_slice h (Or.inr h₂)
  exact Boundary.Matching.grid_of_cover h (Or.inl h₃)

/-- Explicit deficit cap, including the band endpoint 2L−5. -/
theorem deficit_le {a b c : ℕ} (h : Strict a b c)
    (hc : 2 * L a b ≤ c + 5) : deficit a b c ≤ lim a b := by
  have ha := h.first
  have hb := h.ordered₁
  have hl : 6 ≤ L a b := by unfold L; omega
  obtain ⟨hr,hr'⟩ := expected_pos_lt_product h
  have he := ((critical_plateau (by omega : 2≤a+b) hr hr'.le (by omega : 0 < L a b+c)).mp
    (rfl : expected a b c = expected a b c)).2
  have ha₁ : a*b=deficit a b c+expected a b c := by unfold deficit; omega
  change deficit a b c ≤ a*b*L a b/(3*L a b-5)
  apply (Nat.le_div_iff_mul_le (show 0 < 3*L a b-5 by omega)).mpr
  calc
    _ ≤ deficit a b c * (L a b+c) := Nat.mul_le_mul_left _ (by omega)
    _ = deficit a b c * L a b + deficit a b c * c := by rw [Nat.mul_add]
    _ ≤ deficit a b c * L a b + expected a b c * L a b := Nat.add_le_add_left he _
    _ = a*b*L a b := by rw [← Nat.add_mul,←ha₁]

theorem upper_grid {a b c : ℕ} (routes : Sat (needed a))
    (h : Strict a b c) (ha : a≤24) (hu : b≤34)
    (hc : 2 * L a b ≤ c + 5) (hd : 3*b < deficit a b c) :
    GridSpan a b c (expected a b c) := by
  let cap := Upper a b - 1
  have hh := h.upper
  have hcap : c ≤ cap := by unfold cap; omega
  have htop := strict_plateauTop_of_cap h hcap (by unfold cap; omega)
  obtain ⟨hct,_,hr,_⟩ := plateauTop_spec h hcap
  let t := plateauTop a b (expected a b c) cap
  apply grid_from_plateauTop h hcap
  apply complex_of_grid
  by_cases hh₁ : easy a b t = true
  · exact easy_grid htop hh₁
  have hr' := expected_pos_lt_product h
  have he : a*b-deficit a b c=expected a b c := by unfold deficit; omega
  have heq : t = top a b (deficit a b c) := by
    unfold top
    rw [he]
    rfl
  have hmem := mem_needed h.ordered₁ hu hd (deficit_le h hc)
    (c:=t) (by change c ≤ t at hct; unfold L at hc; omega) heq
    ((rank_eq a b t).trans (hr.trans he.symm)) (Bool.eq_false_iff.mpr hh₁)
  have hg := grid_of_routed (routes hmem)
  rw [show (a+32*b+4096*t)%32=a by omega,
      show (a+32*b+4096*t)/32%128=b by omega,
      show (a+32*b+4096*t)/4096=t by omega] at hg
  exact hg

#print axioms easy_grid
#print axioms deficit_le
#print axioms upper_grid
end RectangularH3.SplitBatch27.Narrow
