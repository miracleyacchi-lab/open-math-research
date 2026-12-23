import WidthEvenRay1225
import PencilWideGate
namespace RectangularH3.WidthStep
open scoped Nat

/-- V24 §5.9 rank at a=6,d=2, exact on every width b≥6.
The correction 9/(b+3) lies in (0,1] including the first width. -/
theorem expected_six_short1302 {b : ℕ} (hb : 6≤b) :
    expected 6 b (b+2)=3*b-2 := by
  change 6*b*(b+2) ⌈/⌉ (6+b+(b+2)-2)=3*b-2
  rw [ceil_eq_iff (by omega : 0<6+b+(b+2)-2) (by omega : 0<3*b-2)]
  have hD : 6+b+(b+2)-2=2*(b+3) := by omega
  rw [hD]
  constructor
  · apply Int.ofNat_lt.mp
    push_cast [Nat.cast_sub (show 2≤3*b by omega), Nat.cast_sub (show 1≤3*b-2 by omega)]
    nlinarith
  · apply Int.ofNat_le.mp
    push_cast [Nat.cast_sub (show 2≤3*b by omega)]
    nlinarith

/-- The literal Pencil base at (6,6,8) and accepted physical width
extension prove the whole even-width short-third-edge ray. -/
theorem grid_six_short_even1302 {b : ℕ} (hb : 6≤b) (he : b%2=0) :
    GridSpan 6 b (b+2) (expected 6 b (b+2)) := by
  have hbase : GridSpan 6 6 (6+2) (expected 6 6 (6+2)) := by
    rw [expected_six_short1302 (by decide)]
    apply ShortPencil.Wide.grid_gate
    decide +kernel
  obtain ⟨n,hn⟩ : ∃ n, b=6+2*n := ⟨(b-6)/2,by omega⟩
  have h : ∀ n : ℕ,GridSpan 6 (6+2*n) (6+2*n+2) (expected 6 (6+2*n) (6+2*n+2)) := by
    intro n
    induction n with
    | zero => simpa using hbase
    | succ j ih =>
      let B:=6+2*j
      have hB : 6≤B := by dsimp[B];omega
      have hM : B+(B+2)-2*(2*expected 6 B (B+2)/6)≤6-2 := by
        rw [expected_six_short1302 hB];omega
      have hStep := width_step_margin1140 (a:=6) (b:=B) (c:=B+2)
        (by decide) (by omega) (by omega) hM ih
      have hR : expected 6 (B+2) (B+2+2)=expected 6 B (B+2)+6 := by
        rw [expected_six_short1302 (by omega : 6≤B+2),expected_six_short1302 hB]
        omega
      rw [←hR] at hStep
      simpa [B,Nat.mul_succ,Nat.add_assoc] using hStep
  rw [hn]
  exact h n

#print axioms expected_six_short1302
#print axioms grid_six_short_even1302
end RectangularH3.WidthStep
