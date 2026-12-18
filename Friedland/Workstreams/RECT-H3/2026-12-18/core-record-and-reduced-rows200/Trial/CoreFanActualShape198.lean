import CoreFanActualShapeParams199
import Mathlib.Tactic.Linarith
import CoreFanCeilShape197

/-! Convert the analytic inequalities back into the exact natural
dimensions used by the CORE_FANS roster and private slot allocation. -/
namespace RectangularH3.FortyEight.SmallWide

theorem coreFan_actual_shape198 {a b c : ℕ} (s : Strict a b c)
    (ha : 13≤a) (hA : a≤24) (hb : 600≤b) (hc : 2*L a b≤c+5)
    (hdef : 3*b<deficit a b c) :
    let e := deficit a b c
  let l : ℝ := L a b
  let Q : ℝ := (e:ℝ)/l
  let U : ℝ := l/((c:ℝ)-l)
  let q : ℕ := (⌈Q+max 0 (U-1)⌉ : ℤ).toNat
  let B := b-(q+2)
  obtain ⟨hq3',hq8',hqA',hkb,hlo,hhi,h4⟩ := coreFan_actual_shape_parameters199 s ha hA hb hc hdef
  change q+2<b at hkb
  have hBp : 0<B := Nat.sub_pos_of_lt hkb
  obtain ⟨m,hk,hh,hma,hmb⟩ := coreFan_choose_shape197 (by omega : 9≤a) hb hq3' hq8' hqA' hkb hlo hhi h4
  obtain ⟨hp,hT,hcap,hTc⟩ := coreFan_reserveCapacity197 m hma hmb
  refine ⟨m,hk,?_,hp,?_,hT,hcap,hTc⟩
  · rw [hk]
    exact hh
  · rw [hk]
    exact hBp

#print axioms coreFan_actual_shape198
end RectangularH3.FortyEight.SmallWide
