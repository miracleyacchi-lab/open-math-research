import Target
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact cyclic six-source budget of SIX_ONE §1.
No point or receiver-rank claim is inferred from this arithmetic. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators Nat

theorem six_deficit_floor {b c : ℕ} (hb : 27 ≤ b) :
    deficit 6 b c = 6*b*(b+4)/(b+4+c) := by
  have hden : 6+b+c-2 = b+4+c := by omega
  have hd : 0 < b+4+c := by omega
  have hq : 6*b*(b+4)/(b+4+c) ≤ 6*b := by
    apply Nat.div_le_of_le_mul
    calc
      6*b*(b+4) ≤ 6*b*(b+4+c) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      _ = _ := Nat.mul_comm _ _
  have heq :
      (6*b*(b+4)/(b+4+c))*(b+4+c) + 6*b*(b+4)%(b+4+c) = 6*b*(b+4) := by
    have h := Nat.div_add_mod (6*b*(b+4)) (b+4+c)
    rwa [Nat.mul_comm] at h
  have hm := Nat.mod_lt (6*b*(b+4)) hd
  have hun : (6*b - 6*b*(b+4)/(b+4+c)) * (b+4+c) =
      6*b*c + 6*b*(b+4)%(b+4+c) := by
    rw [Nat.sub_mul]
    have h := Nat.mul_add (6*b) (b+4) c
    omega
  have hr : expected 6 b c = 6*b - 6*b*(b+4)/(b+4+c) := by
    unfold expected
    rw [hden, Nat.ceilDiv_eq_add_pred_div]
    have hh : (6*b*c+(b+4+c)-1)/(b+4+c) = 6*b - 6*b*(b+4)/(b+4+c) := by
      apply Nat.le_antisymm
      · apply Nat.lt_succ_iff.mp
        apply (Nat.div_lt_iff_lt_mul hd).mpr
        rw [Nat.succ_eq_add_one, Nat.add_mul, hun, one_mul]
        omega
      · apply (Nat.le_div_iff_mul_le hd).mpr
        rw [hun]
        omega
    exact hh
  rw [deficit, hr, Nat.sub_sub_self hq]

/-- The one-unit seam is exactly one of the two column widths in question. -/
theorem six_one_width {b c : ℕ} (hb : 27 ≤ b) (hE : deficit 6 b c = 2*b+1) :
    c = 2*b+5 ∨ c = 2*b+6 := by
  have hc0 : 0 < b+4+c := by omega
  rw [six_deficit_floor hb] at hE
  have hlo := (Nat.le_div_iff_mul_le hc0).mp hE.ge
  have hhi := (Nat.div_lt_iff_lt_mul hc0).mp (show 6*b*(b+4)/(b+4+c)<2*b+2 by omega)
  have hlow : 2*b+5 ≤ c := by
    by_contra! h
    have hi : (2*b+2)*(b+4+c) ≤ (2*b+2)*(3*b+8) :=
      Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have high : c ≤ 2*b+6 := by
    by_contra! h
    have hi : (2*b+1)*(3*b+11) ≤ (2*b+1)*(b+4+c) :=
      Nat.mul_le_mul_left _ (by omega)
    nlinarith
  omega

def sixK (b : ℕ) (i : Fin 6) : ℕ :=
  let k := b/3
  let s := b%3
  let x := k - (if s = 0 then 1 else 0)
  let y := k + (if s = 2 then 1 else 0)
  match i.val with
  | 0 => x
  | 1 => y+1
  | 2 => k
  | 3 => x+1
  | 4 => y
  | _ => k+1


def sixM (b : ℕ) (i : Fin 6) : ℕ := b-sixK b i

def sixD (i : Fin 6) : ℕ := if i.val%2=0 then 1 else 0

/-- Packet size at an even receiver. The odd receiver uses the complement. -/
def evenPackets (b : ℕ) (g : Fin 6) : ℕ :=
  if b%3=0 ∧ sixK b g=b/3 then 2
  else if b%3=2 ∧ sixK b g=b/3+1 then 3 else 0

def recvPackets (b : ℕ) (g : Fin 6) : ℕ :=
  if g.val%2=0 then evenPackets b g
  else sixM b (g+3)-evenPackets b (g+1)

theorem sixK_range {b : ℕ} (hb : 27 ≤ b) (i : Fin 6) :
    b/3-1 ≤ sixK b i ∧ sixK b i ≤ b/3+2 := by
  fin_cases i <;> simp [sixK] <;> (try split_ifs) <;> omega

theorem sixM_majorizes_K {b : ℕ} (hb : 27 ≤ b) (i g : Fin 6) :
    sixK b g ≤ sixM b i := by
  have hi := (sixK_range hb i).2
  have hg := (sixK_range hb g).2
  unfold sixM
  omega

theorem sixK_sum {b : ℕ} (hb : 27 ≤ b) : (∑ i, sixK b i) = 2*b+1 := by
  have hs : b%3<3 := Nat.mod_lt _ (by decide)
  rw [Fin.sum_univ_six]
  simp [sixK]
  split_ifs <;> omega

theorem sixM_sum {b c : ℕ} (hb : 27 ≤ b) (hE : deficit 6 b c=2*b+1) :
    (∑ i, sixM b i) = expected 6 b c := by
  have hk := sixK_sum hb
  have hcomb : (∑ i : Fin 6, (sixM b i+sixK b i)) = 6*b := by
    have hp (i : Fin 6) : sixM b i+sixK b i=b := by
      have hi := (sixK_range hb i).2
      unfold sixM
      omega
    simp [hp, Nat.mul_comm]
  rw [Finset.sum_add_distrib, hk] at hcomb
  unfold deficit at hE
  omega

-- The finite work below splits only three residues and six cyclic positions;
-- it does not enumerate widths or run a tensor-rank check.
theorem six_cyclic_residual {b : ℕ} (hb : 27 ≤ b) (i : Fin 6) :
    sixM b i + 1 = (sixK b (i+1)-1) + (sixK b (i+2)-1) + sixD i + 2 := by
  have hs : b%3<3 := Nat.mod_lt _ (by decide)
  fin_cases i <;> norm_num [sixM,sixK,sixD,Fin.val_add] <;> (try split_ifs) <;> omega

theorem six_packet_split {b : ℕ} (hb : 27 ≤ b) (i : Fin 6) (hi : i.val%2=0) :
    recvPackets b (i+4) + recvPackets b (i+3) = sixM b i := by
  have hs : b%3<3 := Nat.mod_lt _ (by decide)
  fin_cases i <;>
    norm_num [recvPackets,evenPackets,sixM,sixK,Fin.val_add] at * <;>
    (try split_ifs) <;> omega

private theorem minus_two (i : Fin 6) : i-2 = i+4 := by
  fin_cases i <;> decide

theorem six_receiver_budget {b U : ℕ} (hb : 27 ≤ b) (hU : U=6 ∨ U=7) (g : Fin 6) :
    sixK b g * (U - sixD (g-2)) ≤ 2*b - sixD (g-2) + recvPackets b g := by
  have hs : b%3<3 := Nat.mod_lt _ (by decide)
  rw [minus_two]
  rcases hU with rfl|rfl <;> fin_cases g <;>
    norm_num [recvPackets,evenPackets,sixM,sixK,sixD,Fin.val_add] <;>
    (try split_ifs) <;> omega

#print axioms six_deficit_floor
#print axioms six_one_width
#print axioms sixK_range
#print axioms sixM_majorizes_K
#print axioms sixK_sum
#print axioms sixM_sum
#print axioms six_cyclic_residual
#print axioms six_packet_split
#print axioms six_receiver_budget
end RectangularH3.FirstAxes.SixOne
