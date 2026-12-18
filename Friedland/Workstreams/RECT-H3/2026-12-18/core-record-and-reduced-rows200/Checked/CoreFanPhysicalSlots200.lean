import CoreFanCapacity197
import CoreFanReserveSlots192

/-! Convert the selected reserve shape into the actual finite types of
the record. This consumes the numeric capacity, not a private-coordinate
existence assumption. -/
namespace RectangularH3.FortyEight.SmallWide

theorem coreFan_shape_order200 (m : ReserveShape197) :
    let P := reserveParams197 m
    0<P.h ∧ P.h≤P.k ∧ P.k≤P.p := by
  cases m with
  | upper q => fin_cases q <;> decide
  | lower q => fin_cases q <;> decide
  | eightWide => decide

theorem ceil_mul_le_cover200 {e B h : ℕ} (hB : 0<B) (hh : h=(e+B-1)/B) :
    e≤h*B := by
  have hm := Nat.mod_lt (e+B-1) hB
  have he := Nat.mod_add_div (e+B-1) B
  rw [←hh,Nat.mul_comm B h] at he
  omega

theorem coreFan_physical_slots200 (m : ReserveShape197) {a b e : ℕ}
    (ha : (reserveParams197 m).a₀≤a) (hb : (reserveParams197 m).b₀≤b)
    (hB : 0<b-(reserveParams197 m).k)
    (hh : (reserveParams197 m).h=(e+(b-(reserveParams197 m).k)-1)/(b-(reserveParams197 m).k)) :
    let P := reserveParams197 m
    let s := a-P.p
    let B := b-P.k
    let T := B/P.h
    ∃ (mark : Fin P.k ↪ Fin P.p) (core : Fin P.h ↪ Fin P.p)
      (_extra : ReserveCell192 mark ↪ Fin s × Fin (T-P.k)),
      P.p+s=a ∧ P.k+B=b ∧ 0<s ∧ P.k≤T ∧ T*P.h≤B ∧ e≤P.p*B ∧ ∃ e : Fin P.h ↪ Fin P.k, core = e.trans mark := by
  let P := reserveParams197 m
  let s := a-P.p
  let B := b-P.k
  let T := B/P.h
  obtain ⟨hp,hT,hcap,hTB⟩ := coreFan_reserveCapacity197 m ha hb
  obtain ⟨hh0,hhk,hkp⟩ := coreFan_shape_order200 m
  change P.p<a at hp
  change P.k≤T at hT
  change (a-1)*P.k≤s*T at hcap
  change T*P.h≤B at hTB
  change 0<P.h at hh0
  change P.h≤P.k at hhk
  change P.k≤P.p at hkp
  have hp0 : 0<P.p := hh0.trans_le (hhk.trans hkp)
  have hps : P.p+s=a := Nat.add_sub_of_le hp.le
  have hkb : P.k+B=b := Nat.add_sub_of_le (by change 0<b-P.k at hB; omega)
  have hcap' : (P.p+s-1)*P.k≤s*T := by simpa only [hps] using hcap
  let mark := Fin.castLEEmb hkp
  let core := Fin.castLEEmb (hhk.trans hkp)
  let extra := reserveExtras192 mark hT hp0 hcap'
  have he : e≤P.p*B := (ceil_mul_le_cover200 hB hh).trans
    (Nat.mul_le_mul_right B (hhk.trans hkp))
  exact ⟨mark,core,extra,hps,hkb,Nat.sub_pos_of_lt hp,hT,hTB,he,Fin.castLEEmb hhk,by ext; rfl⟩

#print axioms coreFan_physical_slots200
end RectangularH3.FortyEight.SmallWide
