import SixOneActualWidthResidue
import Target
namespace RectangularH3.FirstAxes.SixOne
open scoped Nat
/-- Read the original paper's floor equation from the literal H3 rank. -/
theorem literal_six_deficit_floor {b c : ℕ} (hb : 27 ≤ b) (hc : b < c) :
    deficit 6 b c = 6*b*(b+4)/(b+4+c) := by
  let N := 6*b
  let d := b+4+c
  let q := (N*c) ⌈/⌉ d
  let E := N-q
  have hd : 0<d := by dsimp [d]; omega
  have hn : 0<N := by dsimp [N]; omega
  have hqN : q≤N := (ceilDiv_le_iff_le_mul hd).mpr (by
    rw [mul_comm N c]
    exact Nat.mul_le_mul_right N (by dsimp [d]; omega))
  have hmin : N*c ≤ d*q := (ceilDiv_le_iff_le_mul hd).mp (show q≤q from le_rfl)
  have hqp : 0<q := by
    have hnc : 0<N*c := Nat.mul_pos hn (by omega)
    by_contra! hh
    have hh' : q=0 := by omega
    rw [hh',mul_zero] at hmin
    omega
  have hmax : d*(q-1)<N*c :=
    lt_of_not_ge (fun h => (show ¬q≤q-1 by omega) ((ceilDiv_le_iff_le_mul hd).mpr h))
  have htotal : d*N = N*(b+4)+N*c := by dsimp [d]; ring
  have hc₁ : d*E+d*q=d*N := by rw [← Nat.mul_add]; congr 1; dsimp [E]; omega
  have hc₂ : d*(E+1)+d*(q-1)=d*N := by rw [← Nat.mul_add]; congr 1; dsimp [E]; omega
  have he₁ : E*d ≤ N*(b+4) := by rw [mul_comm E d]; omega
  have he₂ : N*(b+4)<(E+1)*d := by rw [mul_comm (E+1) d]; omega
  have he : E = (N*(b+4))/d := le_antisymm
    ((Nat.le_div_iff_mul_le hd).mpr he₁)
    (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hd).mpr he₂))
  unfold deficit expected
  rw [show 6+b+c-2=d by dsimp [d]; omega]
  exact he

theorem literal_six_one_widths {b c : ℕ} (hb : 27 ≤ b) (hc : b<c)
    (hE : deficit 6 b c=2*b+1) :
    c=2*b+5 ∨ c=2*b+6 :=
  actual_oneUnit_widths hb ((literal_six_deficit_floor hb hc).symm.trans hE)
end RectangularH3.FirstAxes.SixOne
