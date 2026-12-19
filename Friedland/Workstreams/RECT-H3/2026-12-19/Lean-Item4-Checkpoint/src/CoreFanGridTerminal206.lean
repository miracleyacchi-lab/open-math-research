import CoreFanActualBudget201
import Target

/-! Reconstructed from the previously checked local version. The
post-reset copy still needs an independent replay after restoring
CoreFanActualBudget201 and Target. -/
namespace RectangularH3.FortyEight.SmallWide
open scoped Nat

def CoreFanChargedObstruction206 (a b c : ℕ) : Prop :=
  ∃ w g fee : ℕ,
    0<w ∧ w<L a b ∧ 0<g ∧ w+g≤deficit a b c ∧
    fee+(1+expected a b c*w-c*(w+g)) ≤ (w+g)*(deficit a b c-(w+g)) ∧
    let l : ℝ := L a b
    let Q : ℝ := (deficit a b c:ℝ)/l
    let u := Q-1
    let U : ℝ := l/((c:ℝ)-l)
    let k : ℝ := (⌈Q+max 0 (U-1)⌉ : ℤ)+2
    let x : ℝ := (w:ℝ)/l
    let y : ℝ := (g:ℝ)/w
    (((u/(1+U)≤y) ∧ (y<u → (u-y)/(1-x)≤U) ∧ k*(l-w)*g≤fee) ∨
      (x≤((a:ℝ)+k-3)/l ∧ 1≤k ∧ 0<(b:ℝ)-k+1 ∧
        ((b:ℝ)-k+1≤l-w) ∧ k*(l-w-k+1)*g≤fee))

theorem coreFan_expected_charge_rank206 {a b c : ℕ} (ha : 13≤a) :
    (c:ℝ)*((deficit a b c:ℝ)/L a b)≤expected a b c := by
  have hL : 0<L a b := by unfold L; omega
  have hD : 0<a+b+c-2 := by omega
  have hd : a+b+c-2=L a b+c := by unfold L; omega
  have hb : a*b*c ≤ (a+b+c-2)*expected a b c :=
    (ceilDiv_le_iff_le_mul hD).mp (show expected a b c≤expected a b c from le_rfl)
  have hRle : expected a b c≤a*b := by
    apply (ceilDiv_le_iff_le_mul hD).mpr
    rw [Nat.mul_comm (a+b+c-2)]
    exact Nat.mul_le_mul_left (a*b) (by omega)
  rw [hd] at hb
  have ht : deficit a b c + expected a b c = a*b := Nat.sub_add_cancel hRle
  rw [← ht, Nat.add_mul, Nat.add_mul, Nat.mul_comm c (expected a b c)] at hb
  have hz : c*deficit a b c ≤ expected a b c*L a b := by
    rw [Nat.mul_comm c, Nat.mul_comm (expected a b c)]
    exact Nat.add_le_add_iff_right.mp hb
  have hLR : (0:ℝ)<L a b := by exact_mod_cast hL
  rw [← mul_div_assoc,div_le_iff₀ hLR]
  exact_mod_cast hz

theorem coreFan_grid_of_actual_charge206 {a b c : ℕ} (s : Strict a b c)
    (ha : 13≤a) (hA : a≤24) (hb : 600≤b) (hc : 2*L a b≤c+5)
    (hdef : 3*b<deficit a b c)
    (actualCharge : ¬ ComplexSpan a b c (expected a b c) →
      CoreFanChargedObstruction206 a b c) :
    GridSpan a b c (expected a b c) := by
  classical
  apply grid_of_complex
  by_contra hn
  obtain ⟨w,g,fee,hw,hwL,hg,hE,hBudget,hFee⟩ := actualCharge hn
  exact coreFan_actual_budget_impossible201 s ha hA hb hc hdef hw hwL hg hE
    (coreFan_expected_charge_rank206 (b:=b) (c:=c) ha) hBudget hFee

#print axioms coreFan_grid_of_actual_charge206
end RectangularH3.FortyEight.SmallWide
