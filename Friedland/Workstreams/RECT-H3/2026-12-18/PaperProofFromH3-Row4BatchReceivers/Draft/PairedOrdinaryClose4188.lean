import PairedTaggedClose188
import PairedThirdBridge188
import PairedPhysical4188
import PairedOrdinaryMiddle4188
import PairedOrdinaryComboRows4188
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
private theorem ordinary4_unit_receipt (i : Fin 28) :
    rawReceipt4 (midUnitSlots4 i)=(unit4MiddleLabels i).map some := by
  fin_cases i <;> decide +kernel

private theorem ordinary4_unit_tag (i : Fin 28) (j : Fin 28) :
    rawMiddle4 (midUnitSlots4 i) j=some (midUnit4.labels i j) := by
  have hjL : j.val<(unit4MiddleLabels i).length :=
    Nat.lt_of_lt_of_eq j.isLt (unit4OK i).length_eq.symm
  have hjR : j.val<(rawReceipt4 (midUnitSlots4 i)).length :=
    Nat.lt_of_lt_of_eq j.isLt (rawCheck4 (midUnitSlots4 i)).1.symm
  have h := congrArg (fun l : List (Option ℕ) => l[j.val]?) (ordinary4_unit_receipt i)
  simp only [List.getElem?_map,List.getElem?_eq_getElem hjR,
    List.getElem?_eq_getElem hjL,Option.map_some] at h
  have he : rawEntry188 4 rawReceipt4 labels4 rawCheck4 (midUnitSlots4 i) j=
      some (unit4MiddleLabels i)[j.val] :=
    Option.some.inj h
  unfold rawMiddle4 rawMiddle188
  rw [he]
  apply congrArg some
  apply Fin.ext
  exact Nat.mod_eq_of_lt (unitList_get (unit4OK i) j).1

set_option maxHeartbeats 2000000 in
private theorem ordinary4_bank_tag (i : Fin 17) :
    ∀ u : BankIndex (bank4 i), rawMiddle4 (bankSlots4 i) (bank4Order i u) =
      bankRawLabel (bank4OK i) u := by
  fin_cases i <;> decide +kernel

private theorem ordinary4_readback (x : RawVar 689 71 → ℂ)
    (s : Fin 45) (j : Fin 28) (l : Fin 689) (h : rawMiddle4 s j=some l) :
    middleRows4 x s j = middleRaw x l := by
  have hs := middle4_slot_readback s
  cases hi : decodeMiddle4 s with
  | inl i =>
    rw [hi] at hs
    change midUnitSlots4 i = s at hs
    have he := ordinary4_unit_tag i j
    rw [hs,h] at he
    rw [middleRows4,hi,Sum.elim_inl,←Option.some.inj he]
  | inr i =>
    rw [hi] at hs
    change bankSlots4 i = s at hs
    have hh := ordinary4_bank_tag i ((bank4Order i).symm j)
    rw [(bank4Order i).apply_symm_apply,hs,h] at hh
    rw [middleRows4,hi,Sum.elim_inr]
    exact bank_raw_label_eval _ _ _ _ _ hh.symm

private theorem ordinary4_combo (x : RawVar 689 71 → ℂ) (z : ListOf 689 131)
    (hx : ChartsAt roster next (midFramesFor188 4) x)
    (s : Fin 45) (j : Fin 28) (h : rawMiddle4 s j=none) :
    box (axis (4:Fin 16)) (middleRows4 x s j) (z (mark4 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  have hs := middle4_slot_readback s
  cases hi : decodeMiddle4 s with
  | inl i =>
    rw [hi] at hs
    change midUnitSlots4 i = s at hs
    have he := ordinary4_unit_tag i j
    rw [hs,h] at he
    contradiction
  | inr i =>
    rw [hi] at hs
    change bankSlots4 i = s at hs
    have hh := ordinary4_bank_tag i ((bank4Order i).symm j)
    rw [(bank4Order i).apply_symm_apply,hs,h] at hh
    generalize hk : (bank4Order i).symm j = k at hh
    rcases k with (k|k)|(k|k)
    · simp [bankRawLabel] at hh
    · exact middleRows4_bank_combo_origin x z hx s i hi j k hk
    · simp [bankRawLabel] at hh
    · simp [bankRawLabel] at hh

theorem ordinary_receiver4 :
    Nonempty (PairedReceiptCertificate (b:=71) (c:=131)
      roster next (withSplitAddress roster coreWidth tailWidth ink) (4 : Fin 16)) := by
  refine paired_certificate_of_tagged_middle roster next noFixed _
    (midFramesFor188 4)
    (show Fin 86 ⊕ Fin 45 ≃ Fin 131 from finSumFinEquiv)
    mark4 (data4.slot (by decide +kernel)) incomingFits
    (data4.mark_exterior checks4 roster (by intro u j; rfl))
    (data4.mark_fits checks4 (by decide +kernel))
    middleMatrix4 middleRows4 middle4_local
    (fun x _ => middleRows4_project x) rawMiddle4 ordinary4_readback
    (fun x z hx s j l h => raw_origin4 (middleRaw x) z (middleChart roster (midFramesFor188 4) x)
      hx.1 hx.2 s j h) ordinary4_combo

#print axioms ordinary_receiver4
end
end RectangularH3.SmallWide.Paired186.Ordinary
