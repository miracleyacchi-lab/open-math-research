import CoreFanLiteralCharge201
import CoreFanActualContact200

namespace RectangularH3.FortyEight.SmallWide

theorem coreFan_actual_budget_impossible201 {a b c r w g fee : ℕ} (s : Strict a b c)
    (ha : 13≤a) (hA : a≤24) (hb : 600≤b) (hc : 2*L a b≤c+5)
    (hdef : 3*b<deficit a b c)
    (hw : 0<w) (hWL : w<L a b) (hg : 0<g) (hE : w+g≤deficit a b c)
    (hr : (c:ℝ)*((deficit a b c:ℝ)/L a b)≤r)
    (hBudget : fee+(1+r*w-c*(w+g)) ≤ (w+g)*(deficit a b c-(w+g))) :
    let l : ℝ := L a b
    let Q : ℝ := (deficit a b c:ℝ)/l
    let u := Q-1
    let U : ℝ := l/((c:ℝ)-l)
    let k : ℝ := (⌈Q+max 0 (U-1)⌉ : ℤ)+2
    let x : ℝ := (w:ℝ)/l
    let y : ℝ := (g:ℝ)/w
    (((u/(1+U)≤y) ∧ (y<u → (u-y)/(1-x)≤U) ∧ k*(l-w)*g≤fee) ∨
      (x≤((a:ℝ)+k-3)/l ∧ 1≤k ∧ 0<(b:ℝ)-k+1 ∧
        ((b:ℝ)-k+1≤l-w) ∧ k*(l-w-k+1)*g≤fee)) → False := by
  let l : ℝ := L a b
  let Q : ℝ := (deficit a b c:ℝ)/l
  let u := Q-1
  let U : ℝ := l/((c:ℝ)-l)
  let k : ℝ := (⌈Q+max 0 (U-1)⌉ : ℤ)+2
  let x : ℝ := (w:ℝ)/l
  let y : ℝ := (g:ℝ)/w
  have hln : 0<L a b := lt_trans hw hWL
  have hl : 0<l := by dsimp [l]; exact_mod_cast hln
  have hwR : 0<(w:ℝ) := by exact_mod_cast hw
  have hgR : 0<(g:ℝ) := by exact_mod_cast hg
  have hWL' : (w:ℝ)<l := by dsimp [l]; exact_mod_cast hWL
  have hcL : L a b<c := by unfold L at hc ⊢; omega
  have hx : 0≤x := (div_pos hwR hl).le
  have hX : x<1 := (div_lt_iff₀ hl).2 (by simpa only [one_mul] using hWL')
  have hy : 0<y := div_pos hgR hwR
  let eps : ℝ := 1/(l*(w:ℝ))
  have hep : 0<eps := one_div_pos.mpr (mul_pos hl hwR)
  change (((u/(1+U)≤y) ∧ (y<u → (u-y)/(1-x)≤U) ∧ k*(l-w)*g≤fee) ∨
      (x≤((a:ℝ)+k-3)/l ∧ 1≤k ∧ 0<(b:ℝ)-k+1 ∧
        ((b:ℝ)-k+1≤l-w) ∧ k*(l-w-k+1)*g≤fee)) → False
  intro h
  apply coreFan_actual_contact_impossible200 s ha hA hb hc hdef x y eps hx hX hy hep
  rcases h with ⟨hlo,ht,hfee⟩ | ⟨hxL,hk,hbK,hu,hfee⟩
  · exact .inl ⟨hlo,ht,coreFan_literal_charge201 hln hcL hw hWL.le hE hr hfee hBudget⟩
  · have hd : (k*((b:ℝ)-2*k+2)/((b:ℝ)-k+1))*(l-w)*g≤fee := by
      have h0 := coreFan_discount_fee201 hk hbK hu
      rw [mul_div_assoc k ((b:ℝ)-2*k+2) ((b:ℝ)-k+1)]
      exact (mul_le_mul_of_nonneg_right h0 hgR.le).trans hfee
    exact .inr ⟨hxL,coreFan_literal_charge201 hln hcL hw hWL.le hE hr hd hBudget⟩

#print axioms coreFan_actual_budget_impossible201
end RectangularH3.FortyEight.SmallWide
