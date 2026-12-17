import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.Card

namespace RectangularH3.EarlyTransport46

def receiverSlot {Q e : ℕ} (he : 0<e) (i : Fin Q) : Fin e :=
  ⟨i.val % e, Nat.mod_lt _ he⟩

/-- No congruence collision inside a packet occupying consecutive positions. -/
theorem packetModulo_injective {e p : ℕ} (he : 0<e) (hp : p≤e) (start : ℕ) :
    Function.Injective (fun k : Fin p => (⟨(start+k.val)% e,
      Nat.mod_lt _ he⟩ : Fin e)) := by
  intro i j h
  have hm : (start+i.val)%e=(start+j.val)%e := congrArg Fin.val h
  apply Fin.ext
  rcases le_total i.val j.val with hle|hle
  · by_contra hne
    have hd := (Nat.modEq_iff_dvd' (show start+i.val≤start+j.val by omega)).mp hm
    have hbound := Nat.le_of_dvd (show 0<(start+j.val)-(start+i.val) by omega) hd
    have hi := i.isLt
    have hj := j.isLt
    omega
  · by_contra hne
    have hd := (Nat.modEq_iff_dvd' (show start+j.val≤start+i.val by omega)).mp hm.symm
    have hbound := Nat.le_of_dvd (show 0<(start+i.val)-(start+j.val) by omega) hd
    have hi := i.isLt
    have hj := j.isLt
    omega

theorem ceilSlot_cover (Q : ℕ) {e : ℕ} (he : 0<e) :
    Q≤((Q+e-1)/e)*e := by
  have hr := Nat.mod_lt (Q+e-1) he
  have hs := Nat.mod_add_div' (Q+e-1) e
  omega

/-- The quotient indexes the occurrences of this slot, without any scan. -/
def receiverSlotFibre {Q e C : ℕ} (he : 0<e) (hC : Q≤C*e) (g : Fin e) :
    {i : Fin Q // receiverSlot he i=g} ↪ Fin C where
  toFun i := ⟨i.val.val/e, (Nat.div_lt_iff_lt_mul he).mpr (i.val.isLt.trans_le hC)⟩
  inj' i j h := by
    have hd : i.val.val/e=j.val.val/e := congrArg Fin.val h
    have hr : i.val.val%e=j.val.val%e :=
      congrArg Fin.val (i.property.trans j.property.symm)
    apply Subtype.ext
    apply Fin.ext
    calc
      i.val.val = i.val.val%e+e*(i.val.val/e) := (Nat.mod_add_div _ _).symm
      _ = j.val.val%e+e*(j.val.val/e) := by rw [hr,hd]
      _ = j.val.val := Nat.mod_add_div _ _

theorem receiverSlot_card {Q e : ℕ} (he : 0<e) (g : Fin e) :
    Fintype.card {i : Fin Q // receiverSlot he i=g}≤(Q+e-1)/e := by
  let f := receiverSlotFibre he (ceilSlot_cover Q he) g
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f f.injective

#print axioms packetModulo_injective
#print axioms receiverSlot_card
end RectangularH3.EarlyTransport46
