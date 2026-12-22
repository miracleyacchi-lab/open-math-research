import OddSevenGroupedT3Budget0450
import Plateau
import Mathlib.Tactic.Linarith

namespace RectangularH3.EarlyTransport46
open scoped Nat
open RectangularH3.Backwards107

theorem expected_odd_seven_t3_0450 {m : ℕ} (hm : 27≤m) :
    expected 7 (2*m+1) (2*m+9)=7*m+9 := by
  unfold expected
  rw [show 7+(2*m+1)+(2*m+9)-2=4*m+15 by omega]
  apply (ceil_eq_iff (show 0<4*m+15 by omega) (show 0<7*m+9 by omega)).mpr
  rw [show 7*m+9-1=7*m+8 by omega]
  constructor <;> nlinarith only [hm]

theorem grouped_hit_odd_seven_t3_0450 {m : ℕ} (hm : 27≤m) :
    activeGroupedHit0411 7 (2*m+1) (2*m+9) := by
  let n := m/9
  let s := m%9
  have hn : 3≤n := by dsimp [n]; omega
  have hs : s<9 := by dsimp [s]; omega
  have he : 9*n+s=m := by dsimp [n,s]; omega
  have h := OddSevenGroupedT30450.grouped_budget n s hn hs
  rw [he] at h
  unfold activeGroupedHit0411 ActiveGroupedGate0411
  rw [expected_odd_seven_t3_0450 hm]
  exact ⟨OddSevenGroupedT30450.M n s,3,OddSevenGroupedT30450.d,
    OddSevenGroupedT30450.A n s,h⟩

theorem grid_odd_seven_t3_0450 {m : ℕ} (hm : 27≤m) :
    GridSpan 7 (2*m+1) (2*m+9) (expected 7 (2*m+1) (2*m+9)) :=
  grid_of_active_grouped_gate0411 (by decide) (grouped_hit_odd_seven_t3_0450 hm)

#print axioms grid_odd_seven_t3_0450
#print axioms grouped_hit_odd_seven_t3_0450
end RectangularH3.EarlyTransport46
