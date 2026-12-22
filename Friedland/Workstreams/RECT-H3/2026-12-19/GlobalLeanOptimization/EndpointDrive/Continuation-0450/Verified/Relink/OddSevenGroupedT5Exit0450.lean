import OddSevenGroupedT5Budget0450
import Plateau
import Mathlib.Tactic.Linarith

namespace RectangularH3.EarlyTransport46
open scoped Nat
open RectangularH3.Backwards107

theorem expected_odd_seven_t5_0450 {m : ℕ} (hm : 128≤m) :
    expected 7 (2*m+1) (2*m+11)=7*m+13 := by
  unfold expected
  rw [show 7+(2*m+1)+(2*m+11)-2=4*m+17 by omega]
  apply (ceil_eq_iff (show 0<4*m+17 by omega) (show 0<7*m+13 by omega)).mpr
  rw [show 7*m+13-1=7*m+12 by omega]
  constructor <;> nlinarith only [hm]

/-- Every m≥128, not a selected congruence class. Write m=4n+s with
0≤s<4. The same physical grouped allocation realizes all residues. -/
theorem grouped_hit_odd_seven_t5_0450 {m : ℕ} (hm : 128≤m) :
    activeGroupedHit0411 7 (2*m+1) (2*m+11) := by
  let n := m/4
  let s := m%4
  have hn : 32≤n := by dsimp [n]; omega
  have hs : s<4 := by dsimp [s]; omega
  have he : 4*n+s=m := by dsimp [n,s]; omega
  have h := OddSevenGroupedT50450.grouped_budget n s hn hs
  rw [he] at h
  unfold activeGroupedHit0411 ActiveGroupedGate0411
  rw [expected_odd_seven_t5_0450 hm]
  exact ⟨OddSevenGroupedT50450.M n s,4,OddSevenGroupedT50450.d,
    OddSevenGroupedT50450.A n s,h⟩

theorem grid_odd_seven_t5_0450 {m : ℕ} (hm : 128≤m) :
    GridSpan 7 (2*m+1) (2*m+11) (expected 7 (2*m+1) (2*m+11)) :=
  grid_of_active_grouped_gate0411 (by decide) (grouped_hit_odd_seven_t5_0450 hm)

#print axioms grid_odd_seven_t5_0450
#print axioms grouped_hit_odd_seven_t5_0450
end RectangularH3.EarlyTransport46
