import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact number of genuine baseline/Fourier radials before deletion.
    This is only the arithmetic eligibility to prune a previously independent list. -/
namespace RectangularH3.FortyEight.Fourier.Main

theorem radial_count (a b e q s r : ℕ)
    (hse : s < e) (hs : 0 < s) (heb : e ≤ b)
    (ha : q + 1 ≤ a) (hr : r ≤ a * b)
    (hbudget : (q * e + s) * b ≤ e * (a * b - r)) :
    let d := b * (e - s) / e
    let N := (a - q - 1) * b + d
    0 < d ∧ d < b ∧ N + ((q * e + s) * b + e - 1) / e = a * b ∧ r ≤ N := by
  dsimp only
  let d := b * (e - s) / e
  let N := (a - q - 1) * b + d
  let k := q * b + (b - d)
  let U := (q * e + s) * b
  change 0 < d ∧ d < b ∧ N + (U + e - 1) / e = a * b ∧ r ≤ N
  have he : 0 < e := by omega
  have hb : 0 < b := by omega
  have hd₁ : e * d ≤ b * (e - s) := Nat.mul_div_le _ _
  have hd₂ : b * (e - s) < e * (d + 1) := Nat.lt_mul_div_succ _ he
  have hp : 0 < d := by
    apply (Nat.le_div_iff_mul_le he).mpr
    have h := Nat.mul_le_mul_left b (show 1 ≤ e - s by omega)
    simpa using le_trans heb (by simpa using h)
  have hlt : d < b := by
    apply (Nat.div_lt_iff_lt_mul he).2
    have h := Nat.mul_lt_mul_of_pos_left (show e - s < e by omega) hb
    simpa only [mul_comm b e] using h
  have hcomp : b * (e - s) + s * b = b * e := by
    have h := congrArg (fun z => b * z) (show (e - s) + s = e by omega)
    nlinarith only [h]
  have hbcomp : (b - d) * e + d * e = b * e := by
    have h := congrArg (fun z => z * e) (show (b - d) + d = b by omega)
    nlinarith only [h]
  have hU : U = q * b * e + s * b := by dsimp [U]; ring
  have hk : k = q * b + (b - d) := rfl
  have hklo : U ≤ k * e := by
    have h := congrArg (fun z => z * e) hk
    nlinarith only [hU, h, hcomp, hbcomp, hd₁]
  have hkhi : k * e < U + e := by
    have h := congrArg (fun z => z * e) hk
    nlinarith only [hU, h, hcomp, hbcomp, hd₂]
  have hceil : (U + e - 1) / e = k := by
    apply le_antisymm
    · apply Nat.lt_succ_iff.mp
      apply (Nat.div_lt_iff_lt_mul he).mpr
      rw [Nat.succ_mul]
      omega
    · exact (Nat.le_div_iff_mul_le he).mpr (by omega)
  have hNk : N + k = a * b := by
    have h := congrArg (fun z => z * b) (show (a - q - 1) + q + 1 = a by omega)
    have hbd : (b - d) + d = b := by omega
    dsimp [N, k]
    nlinarith only [h, hbd]
  have hlimit : (U + e - 1) / e ≤ a * b - r := by
    have hUbudget : U ≤ e * (a * b - r) := hbudget
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul he).mpr
    rw [Nat.succ_mul, mul_comm (a * b - r) e]
    omega
  refine ⟨hp, hlt, hceil ▸ hNk, ?_⟩
  rw [hceil] at hlimit
  omega

#print axioms radial_count
end RectangularH3.FortyEight.Fourier.Main
