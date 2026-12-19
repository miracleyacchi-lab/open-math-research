import CoreFanHigherActualShape350

namespace RectangularH3.FortyEight.SmallWide

theorem fan_actual_height_dispatch410 {a b c q : ℕ} (s : Strict a b c)
    (ha : 13≤a) (ha' : a≤24) (hb : 600≤b) (hc : 2*L a b≤c+5)
    (he : 3*b<deficit a b c)
    (hq : (q : ℤ) = ⌈((deficit a b c : ℕ) : ℝ) / L a b +
      max 0 ((L a b : ℝ) / ((c : ℝ) - L a b) - 1)⌉) :
    let B := b-(q+2)
    let h := (deficit a b c+B-1)/B
    h=q ∨ h=q+1 := by
  let ℓ : ℝ := L a b
  let Q : ℝ := (deficit a b c : ℕ)/ℓ
  let U : ℝ := ℓ/((c:ℝ)-ℓ)
  have hlN : 0<L a b := by unfold L; omega
  have hl : 0<ℓ := by dsimp [ℓ]; exact_mod_cast hlN
  have hEQ : Q*ℓ=(deficit a b c:ℝ) := div_mul_cancel₀ _ hl.ne'
  have hreal : (3:ℝ)*b < Q*ℓ := by rw [hEQ]; exact_mod_cast he
  obtain ⟨⟨_,hU⟩,hQ,_,hShape⟩ := coreFan_critical_input198 s ha hb hc
  have hsel := coreFan_real_selection198 (by exact_mod_cast ha) (by exact_mod_cast ha')
    (by exact_mod_cast hb) hShape hreal hQ hU
  change (q:ℤ)=⌈Q+max 0 (U-1)⌉ at hq
  dsimp only at hsel
  rw [←hq] at hsel
  have hqL : 3≤q := by exact_mod_cast hsel.1
  have hqU : q≤8 := by exact_mod_cast hsel.2.1
  let B := b-(q+2)
  let E := deficit a b c
  have hB : 0<B := by dsimp [B]; omega
  have hBR : (0:ℝ)<(B:ℝ) := by exact_mod_cast hB
  have hlo := hsel.2.2.2.1
  have hhi := hsel.2.2.2.2
  change (q:ℝ)-1<Q*ℓ/((b:ℝ)-((q:ℝ)+2)) at hlo
  change Q*ℓ/((b:ℝ)-((q:ℝ)+2))<(q:ℝ)+1 at hhi
  have hcast : (B:ℝ)=(b:ℝ)-((q:ℝ)+2) := by
    dsimp [B]
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [←hcast,hEQ] at hlo hhi
  have hq1 : 1≤q := by omega
  have hlo' : (q-1)*B<E := by
    have h := (lt_div_iff₀ hBR).mp hlo
    exact_mod_cast (show ((q-1:ℕ):ℝ)*(B:ℝ)<(E:ℝ) by rw [Nat.cast_sub hq1]; simpa only [Nat.cast_one,E] using h)
  have hhi' : E<(q+1)*B := by exact_mod_cast (div_lt_iff₀ hBR).mp hhi
  have hL : q*B≤E+B-1 := by
    have hq' : q=(q-1)+1 := by omega
    calc
      q*B=(q-1)*B+B := by conv_lhs => rw [hq']; rw [Nat.add_mul,one_mul]
      _≤E+B-1 := by omega
  have hU' : E+B-1<(q+2)*B := by
    have e : (q+2)*B=(q+1)*B+B := by ring
    rw [e]
    omega
  have lo := (Nat.le_div_iff_mul_le hB).mpr hL
  have hi := (Nat.div_lt_iff_lt_mul hB).mpr hU'
  change (E+B-1)/B=q ∨ (E+B-1)/B=q+1
  omega

#print axioms fan_actual_height_dispatch410
end RectangularH3.FortyEight.SmallWide
