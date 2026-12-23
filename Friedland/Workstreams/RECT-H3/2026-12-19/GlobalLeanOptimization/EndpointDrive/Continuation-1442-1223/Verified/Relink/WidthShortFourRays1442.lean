import WidthExceptionGrid1405
import WidthJumpRank1442
import PencilWideGate
namespace RectangularH3.WidthStep

/-- Use the actual general-width step with one genuine base and all later
rank-stable widths in its parity ray. -/
theorem width_short_ray1442 {a b d:ℕ}(ha:4≤a) (hb:a≤b) (hd:d<a-2)
    (base:GridSpan a b (b+d) (expected a b (b+d)))
    (hR:∀ n:ℕ, expected a (b+2*(n+1)) (b+2*(n+1)+d)=
      expected a (b+2*n) (b+2*n+d)+a) :
    ∀ n:ℕ, GridSpan a (b+2*n) (b+2*n+d) (expected a (b+2*n) (b+2*n+d)) := by
  intro n
  induction n with
  | zero => simpa using base
  | succ n ih =>
    let B:=b+2*n
    have h := width_short_strict_step1405 ha (by dsimp[B];omega : a≤B)
      (by omega : B≤B+d) (by omega : B+d<a+B-2) ih
    rw [hR n]
    simpa [B,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

theorem grid_five_short_even1442 {b:ℕ}(hb:5≤b) (he:b%2=0) :
    GridSpan 5 b (b+2) (expected 5 b (b+2)) := by
  have h6 : GridSpan 5 6 8 (expected 5 6 8) :=
    ShortPencil.Wide.certified_grid (by decide +kernel)
  have h10 : GridSpan 5 10 12 (expected 5 10 12) :=
    ShortPencil.Wide.certified_grid (by decide +kernel)
  have h8 : GridSpan 5 8 10 (expected 5 8 10) := by
    have h:=width_short_strict_step1405 (by decide : 4≤5)
      (by decide : 5≤6) (by decide : 6≤8) (by decide : 8<5+6-2) h6
    change GridSpan 5 8 10 (expected 5 6 8+5) at h
    rwa [show expected 5 6 8+5=expected 5 8 10 by decide +kernel] at h
  by_cases h : b<10
  · have h0 : b=6∨b=8 := by omega
    rcases h0 with rfl|rfl <;> assumption
  · have hRay := width_short_ray1442 (a:=5) (b:=10) (d:=2)
      (by decide) (by decide) (by decide) h10 (by
        intro n
        rw [expected_five_short_even_tail1442 (by omega) (by omega),
          expected_five_short_even_tail1442 (by omega) (by omega)]
        omega)
    obtain ⟨n,hn⟩ : ∃ n,b=10+2*n := ⟨(b-10)/2,by omega⟩
    rw [hn]
    exact hRay n

theorem grid_six_short_odd1442 {b:ℕ}(hb:6≤b) (he:b%2=1) :
    GridSpan 6 b (b+3) (expected 6 b (b+3)) := by
  have h7 : GridSpan 6 7 10 (expected 6 7 10) :=
    ShortPencil.Wide.certified_grid (by decide +kernel)
  have hRay := width_short_ray1442 (a:=6) (b:=7) (d:=3)
    (by decide) (by decide) (by decide) h7 (by
      intro n
      rw [expected_six_short_odd1442 (by omega),expected_six_short_odd1442 (by omega)]
      omega)
  obtain ⟨n,hn⟩ : ∃ n,b=7+2*n := ⟨(b-7)/2,by omega⟩
  rw [hn]
  exact hRay n

theorem grid_eight_short_odd1442 {b:ℕ}(hb:8≤b) (he:b%2=1) :
    GridSpan 8 b (b+5) (expected 8 b (b+5)) := by
  have h9 : GridSpan 8 9 14 (expected 8 9 14) :=
    ShortPencil.Wide.certified_grid (by decide +kernel)
  have hRay := width_short_ray1442 (a:=8) (b:=9) (d:=5)
    (by decide) (by decide) (by decide) h9 (by
      intro n
      rw [expected_eight_short_odd1442 (by omega),expected_eight_short_odd1442 (by omega)]
      omega)
  obtain ⟨n,hn⟩ : ∃ n,b=9+2*n := ⟨(b-9)/2,by omega⟩
  rw [hn]
  exact hRay n

theorem grid_twelve_short_odd1442 {b:ℕ}(hb:12≤b) (he:b%2=1) :
    GridSpan 12 b (b+9) (expected 12 b (b+9)) := by
  have h13 : GridSpan 12 13 22 (expected 12 13 22) :=
    ShortPencil.Wide.certified_grid (by decide +kernel)
  have h19 : GridSpan 12 19 28 (expected 12 19 28) :=
    ShortPencil.Wide.certified_grid (by decide +kernel)
  have h15 : GridSpan 12 15 24 (expected 12 15 24) := by
    have h:=width_short_strict_step1405 (by decide : 4≤12) (by decide : 12≤13)
      (by decide : 13≤22) (by decide : 22<12+13-2) h13
    change GridSpan 12 15 24 (expected 12 13 22+12) at h
    rwa [show expected 12 13 22+12=expected 12 15 24 by decide +kernel] at h
  have h17 : GridSpan 12 17 26 (expected 12 17 26) := by
    have h:=width_short_strict_step1405 (by decide : 4≤12) (by decide : 12≤15)
      (by decide : 15≤24) (by decide : 24<12+15-2) h15
    change GridSpan 12 17 26 (expected 12 15 24+12) at h
    rwa [show expected 12 15 24+12=expected 12 17 26 by decide +kernel] at h
  by_cases h:b<19
  · have h0 : b=13∨b=15∨b=17 := by omega
    rcases h0 with rfl|rfl|rfl <;> assumption
  · have hRay := width_short_ray1442 (a:=12) (b:=19) (d:=9)
      (by decide) (by decide) (by decide) h19 (by
        intro n
        rw [expected_twelve_short_odd_tail1442 (by omega),expected_twelve_short_odd_tail1442 (by omega)]
        omega)
    obtain ⟨n,hn⟩ : ∃ n,b=19+2*n := ⟨(b-19)/2,by omega⟩
    rw [hn]
    exact hRay n

#print axioms width_short_ray1442
#print axioms grid_five_short_even1442
#print axioms grid_six_short_odd1442
#print axioms grid_eight_short_odd1442
#print axioms grid_twelve_short_odd1442
end RectangularH3.WidthStep
