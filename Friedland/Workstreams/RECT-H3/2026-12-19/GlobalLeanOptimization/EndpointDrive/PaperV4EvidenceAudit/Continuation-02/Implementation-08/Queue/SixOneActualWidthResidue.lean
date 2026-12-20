import SixOneD1OddRoster
import Target
import Mathlib.Tactic.Ring
namespace RectangularH3.FirstAxes.SixOne
open scoped Nat

theorem actual_oneUnit_widths {b c : ℕ} (hb : 27 ≤ b)
    (hE : 6*b*(b+4)/(b+4+c) = 2*b+1) :
    c=2*b+5 ∨ c=2*b+6 := by
  have hden : 0 < b+4+c := by omega
  have hlo : (2*b+1)*(b+4+c) ≤ 6*b*(b+4) := by
    rw [← hE]
    exact Nat.div_mul_le_self _ _
  have hhi : 6*b*(b+4) < (2*b+2)*(b+4+c) := by
    rw [show 2*b+2=2*b+1+1 by omega,← hE]
    exact (Nat.div_lt_iff_lt_mul hden).mp (Nat.lt_succ_self _)
  have hc₀ : 2*b+5 ≤ c := by
    by_contra! hh
    have hmono : (2*b+2)*(b+4+c) ≤ (2*b+2)*(3*b+8) := Nat.mul_le_mul_left _ (by omega)
    have hpoly : (2*b+2)*(3*b+8) ≤ 6*b*(b+4) := by
      have h₁ : (2*b+2)*(3*b+8) = 6*b*b + 22*b+16 := by ring
      have h₂ : 6*b*(b+4) = 6*b*b + 24*b := by ring
      rw [h₁,h₂]
      omega
    exact (not_lt_of_ge (hmono.trans hpoly)) hhi
  have hc₁ : c ≤ 2*b+6 := by
    by_contra! hh
    have hmono : (2*b+1)*(3*b+11) ≤ (2*b+1)*(b+4+c) := Nat.mul_le_mul_left _ (by omega)
    have hpoly : 6*b*(b+4) < (2*b+1)*(3*b+11) := by
      have h₁ : (2*b+1)*(3*b+11) = 6*b*b + 25*b+11 := by ring
      have h₂ : 6*b*(b+4) = 6*b*b + 24*b := by ring
      rw [h₁,h₂]
      omega
    exact (not_lt_of_ge (hmono.trans hlo)) hpoly
  omega

theorem actual_oneUnit_b_residue {b : ℕ} (hb : 27 ≤ b) :
    ∃ k s, b=3*k+s ∧ 9 ≤ k ∧ s<3 := by
  refine ⟨b/3,b%3,?_,?_,Nat.mod_lt _ (by decide)⟩
  · have := Nat.mod_add_div b 3
    omega
  · omega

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
