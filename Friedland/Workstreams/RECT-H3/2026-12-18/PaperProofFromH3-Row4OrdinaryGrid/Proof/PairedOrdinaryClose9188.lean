import PairedTaggedClose188
import PairedThirdBridge188
import PairedPhysical9188
import PairedOrdinaryMiddle9188
import PairedOrdinaryComboRows9188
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
private theorem ordinary9_unit_receipt (i : Fin 30) :
    rawReceipt9 (midUnitSlots9 i)=(unit9MiddleLabels i).map some := by
  fin_cases i <;> decide +kernel

private theorem ordinary9_unit_tag (i : Fin 30) (j : Fin 28) :
    rawMiddle9 (midUnitSlots9 i) j=some (midUnit9.labels i j) := by
  have hjL : j.val<(unit9MiddleLabels i).length :=
    Nat.lt_of_lt_of_eq j.isLt (unit9OK i).length_eq.symm
  have hjR : j.val<(rawReceipt9 (midUnitSlots9 i)).length :=
    Nat.lt_of_lt_of_eq j.isLt (rawCheck9 (midUnitSlots9 i)).1.symm
  have h := congrArg (fun l : List (Option ℕ) => l[j.val]?) (ordinary9_unit_receipt i)
  simp only [List.getElem?_map,List.getElem?_eq_getElem hjR,
    List.getElem?_eq_getElem hjL,Option.map_some] at h
  have he : rawEntry188 9 rawReceipt9 labels9 rawCheck9 (midUnitSlots9 i) j=
      some (unit9MiddleLabels i)[j.val] :=
    Option.some.inj h
  unfold rawMiddle9 rawMiddle188
  rw [he]
  apply congrArg some
  apply Fin.ext
  exact Nat.mod_eq_of_lt (unitList_get (unit9OK i) j).1

set_option maxHeartbeats 2000000 in
private theorem ordinary9_bank_tag (i : Fin 15) :
    ∀ u : BankIndex (bank9 i), rawMiddle9 (bankSlots9 i) (bank9Order i u) =
      bankRawLabel (bank9OK i) u := by
  fin_cases i <;> decide +kernel

private theorem ordinary9_readback (x : RawVar 689 71 → ℂ)
    (s : Fin 45) (j : Fin 28) (l : Fin 689) (h : rawMiddle9 s j=some l) :
    middleRows9 x s j = middleRaw x l := by
  have hs := middle9_slot_readback s
  cases hi : decodeMiddle9 s with
  | inl i =>
    rw [hi] at hs
    change midUnitSlots9 i = s at hs
    have he := ordinary9_unit_tag i j
    rw [hs,h] at he
    rw [middleRows9,hi,Sum.elim_inl,←Option.some.inj he]
  | inr i =>
    rw [hi] at hs
    change bankSlots9 i = s at hs
    have hh := ordinary9_bank_tag i ((bank9Order i).symm j)
    rw [(bank9Order i).apply_symm_apply,hs,h] at hh
    rw [middleRows9,hi,Sum.elim_inr]
    exact bank_raw_label_eval _ _ _ _ _ hh.symm

private theorem ordinary9_combo (x : RawVar 689 71 → ℂ) (z : ListOf 689 131)
    (hx : ChartsAt roster next (midFramesFor188 9) x)
    (s : Fin 45) (j : Fin 28) (h : rawMiddle9 s j=none) :
    box (axis (9:Fin 16)) (middleRows9 x s j) (z (mark9 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  have hs := middle9_slot_readback s
  cases hi : decodeMiddle9 s with
  | inl i =>
    rw [hi] at hs
    change midUnitSlots9 i = s at hs
    have he := ordinary9_unit_tag i j
    rw [hs,h] at he
    contradiction
  | inr i =>
    rw [hi] at hs
    change bankSlots9 i = s at hs
    have hh := ordinary9_bank_tag i ((bank9Order i).symm j)
    rw [(bank9Order i).apply_symm_apply,hs,h] at hh
    generalize hk : (bank9Order i).symm j = k at hh
    rcases k with (k|k)|(k|k)
    · simp [bankRawLabel] at hh
    · exact middleRows9_bank_combo_origin x z hx s i hi j k hk
    · simp [bankRawLabel] at hh
    · simp [bankRawLabel] at hh

theorem ordinary_receiver9 :
    Nonempty (PairedReceiptCertificate (b:=71) (c:=131)
      roster next (withSplitAddress roster coreWidth tailWidth ink) (9 : Fin 16)) := by
  refine paired_certificate_of_tagged_middle roster next noFixed _
    (midFramesFor188 9)
    (show Fin 86 ⊕ Fin 45 ≃ Fin 131 from finSumFinEquiv)
    mark9 (data9.slot (by decide +kernel)) incomingFits
    (data9.mark_exterior checks9 roster (by intro u j; rfl))
    (data9.mark_fits checks9 (by decide +kernel))
    middleMatrix9 middleRows9 middle9_local
    (fun x _ => middleRows9_project x) rawMiddle9 ordinary9_readback
    (fun x z hx s j l h => raw_origin9 (middleRaw x) z (middleChart roster (midFramesFor188 9) x)
      hx.1 hx.2 s j h) ordinary9_combo

#print axioms ordinary_receiver9
end
end RectangularH3.SmallWide.Paired186.Ordinary
