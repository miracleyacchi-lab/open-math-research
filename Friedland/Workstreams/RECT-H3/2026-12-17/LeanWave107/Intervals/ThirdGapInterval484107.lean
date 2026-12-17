import ThirdRobustGrid107
import Interval484Rank107

namespace RectangularH3.EarlyTransport46
open scoped Nat
set_option maxRecDepth 12000

/-- Third-gap pointwise transport on 484 widths, via a single affine
rank plateau and interval inequalities. No width-wise mask is imported. -/
theorem third_gap_interval_484107 {m : Nat} (hl : 282≤m) (hu : m≤765) :
    GridSpan 23 (2*m) (23+2*m+1) (expected 23 (2*m) (23+2*m+1)) := by
  rw [interval484_rank107 hl hu]
  apply grid_of_third_scalar107 (m := m) (σ := 765-m)
    (n₁ := 12) (n₂ := 11) (N₁ := 12*m+6) (N₂ := 11*m+11)
    (k := 0) (V := 11*m+11) (T := 34*m+28)
    (zlo := 23*265) (zhi := 23*1515) (U₁ := 760) (U₂ := 760)
  all_goals
    first
    | exact interval484_surplus107 hu
    | omega

/-- Public-width formulation: all even b in [564,1530] at a=23. -/
theorem third_gap_even_width_484107 {b : Nat}
    (hl : 564≤b) (hu : b≤1530) (he : b%2=0) :
    GridSpan 23 b (23+b+1) (expected 23 b (23+b+1)) := by
  have hb : b=2*(b/2) := by omega
  obtain ⟨m,hm⟩ : ∃ m : Nat, b=2*m := ⟨b/2,hb⟩
  subst b
  exact third_gap_interval_484107 (by omega) (by omega)

#print axioms third_gap_interval_484107
#print axioms third_gap_even_width_484107
end RectangularH3.EarlyTransport46
