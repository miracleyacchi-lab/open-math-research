import PairedTaggedClose188
import PairedThirdBridge188
import PairedPhysical6188
import PairedOrdinaryMiddle6188
import PairedOrdinaryComboRows6188
import PairedBankRaw187
import PairedOrdinaryFrames0187

namespace RectangularH3.SmallWide.Paired186.Ordinary
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split172 RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Paired187.Ordinary
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem ordinary6_unit_receipt (i : Fin 30) :
    rawReceipt6 (midUnitSlots6 i)=(unit6MiddleLabels i).map some := by
  fin_cases i <;> decide +kernel

private theorem ordinary6_unit_tag (i : Fin 30) (j : Fin 28) :
    rawMiddle6 (midUnitSlots6 i) j=some (midUnit6.labels i j) := by
  have hjL : j.val<(unit6MiddleLabels i).length :=
    Nat.lt_of_lt_of_eq j.isLt (unit6OK i).length_eq.symm
  have hjR : j.val<(rawReceipt6 (midUnitSlots6 i)).length :=
    Nat.lt_of_lt_of_eq j.isLt (rawCheck6 (midUnitSlots6 i)).1.symm
  have h := congrArg (fun l : List (Option ℕ) => l[j.val]?) (ordinary6_unit_receipt i)
  simp only [List.getElem?_map,List.getElem?_eq_getElem hjR,
    List.getElem?_eq_getElem hjL,Option.map_some] at h
  have he : rawEntry188 6 rawReceipt6 labels6 rawCheck6 (midUnitSlots6 i) j=
      some (unit6MiddleLabels i)[j.val] :=
    Option.some.inj h
  unfold rawMiddle6 rawMiddle188
  rw [he]
  apply congrArg some
  apply Fin.ext
  exact Nat.mod_eq_of_lt (unitList_get (unit6OK i) j).1

set_option maxHeartbeats 2000000 in
private theorem ordinary6_bank_tag (i : Fin 15) :
    ∀ u : BankIndex (bank6 i), rawMiddle6 (bankSlots6 i) (bank6Order i u) =
      bankRawLabel (bank6OK i) u := by
  fin_cases i <;> decide +kernel

private theorem ordinary6_readback (x : RawVar 689 71 → ℂ)
    (s : Fin 45) (j : Fin 28) (l : Fin 689) (h : rawMiddle6 s j=some l) :
    middleRows6 x s j = middleRaw x l := by
  have hs := middle6_slot_readback s
  cases hi : decodeMiddle6 s with
  | inl i =>
    rw [hi] at hs
    change midUnitSlots6 i = s at hs
    have he := ordinary6_unit_tag i j
    rw [hs,h] at he
    rw [middleRows6,hi,Sum.elim_inl,←Option.some.inj he]
  | inr i =>
    rw [hi] at hs
    change bankSlots6 i = s at hs
    have hh := ordinary6_bank_tag i ((bank6Order i).symm j)
    rw [(bank6Order i).apply_symm_apply,hs,h] at hh
    rw [middleRows6,hi,Sum.elim_inr]
    exact bank_raw_label_eval _ _ _ _ _ hh.symm

private theorem ordinary6_combo (x : RawVar 689 71 → ℂ) (z : ListOf 689 131)
    (hx : ChartsAt roster next (midFramesFor188 6) x)
    (s : Fin 45) (j : Fin 28) (h : rawMiddle6 s j=none) :
    box (axis (6:Fin 16)) (middleRows6 x s j) (z (mark6 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  have hs := middle6_slot_readback s
  cases hi : decodeMiddle6 s with
  | inl i =>
    rw [hi] at hs
    change midUnitSlots6 i = s at hs
    have he := ordinary6_unit_tag i j
    rw [hs,h] at he
    contradiction
  | inr i =>
    rw [hi] at hs
    change bankSlots6 i = s at hs
    have hh := ordinary6_bank_tag i ((bank6Order i).symm j)
    rw [(bank6Order i).apply_symm_apply,hs,h] at hh
    generalize hk : (bank6Order i).symm j = k at hh
    rcases k with (k|k)|(k|k)
    · simp [bankRawLabel] at hh
    · exact middleRows6_bank_combo_origin x z hx s i hi j k hk
    · simp [bankRawLabel] at hh
    · simp [bankRawLabel] at hh

theorem ordinary_receiver6 :
    Nonempty (PairedReceiptCertificate (b:=71) (c:=131)
      roster next (withSplitAddress roster coreWidth tailWidth ink) (6 : Fin 16)) := by
  refine paired_certificate_of_tagged_middle roster next noFixed _
    (midFramesFor188 6)
    (show Fin 86 ⊕ Fin 45 ≃ Fin 131 from finSumFinEquiv)
    mark6 (data6.slot (by decide +kernel)) incomingFits
    (data6.mark_exterior checks6 roster (by intro u j; rfl))
    (data6.mark_fits checks6 (by decide +kernel))
    middleMatrix6 middleRows6 middle6_local
    (fun x _ => middleRows6_project x) rawMiddle6 ordinary6_readback
    (fun x z hx s j l h => raw_origin6 (middleRaw x) z (middleChart roster (midFramesFor188 6) x)
      hx.1 hx.2 s j h) ordinary6_combo

#print axioms ordinary_receiver6
end
end RectangularH3.SmallWide.Paired186.Ordinary
