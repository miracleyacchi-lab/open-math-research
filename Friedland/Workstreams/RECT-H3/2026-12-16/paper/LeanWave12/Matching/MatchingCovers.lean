import MatchingSliceBudget
import MatchingCases

namespace RectangularH3.Boundary.Matching

theorem grid_of_gate {a b c r : ℕ} (hc : 2≤c) (hL : 2≤a+b)
    (h : Gate a b c r) : GridSpan a b c r := by
  obtain ⟨t,ha,hb,hc',hh⟩ := (gate_iff_exists (by omega : 0<c)).mp h
  exact grid_of_matching_budget ha hb hc hL hc' hh

theorem swap_first {a b c r : ℕ} (h : GridSpan b a c r) : GridSpan a b c r := by
  unfold GridSpan at h ⊢
  rw [Nat.mul_comm b a] at h
  obtain ⟨y,x,z,hh⟩ := h
  refine ⟨x,y,z,fun T => ?_⟩
  obtain ⟨v,u,w,he⟩ := hh (fun j i k => T i j k)
  refine ⟨u,v,w,fun i j k => ?_⟩
  exact (he j i k).trans (Finset.sum_congr rfl (fun _ _ => by ring))

theorem grid_of_cover {a b c : ℕ} (hs : Strict a b c) (h : Covers a b c) :
    GridSpan a b c (expected a b c) := by
  have ha := hs.first
  have hb := hs.ordered₁
  have hc := hs.ordered₂
  rcases h with h|h|h
  · exact grid_of_gate (by omega) (by omega) h
  · exact swap_last (grid_of_gate (by omega) (by omega) h)
  · exact swap_first (swap_last (grid_of_gate (by omega) (by omega) h))

#print axioms grid_of_cover
end RectangularH3.Boundary.Matching
