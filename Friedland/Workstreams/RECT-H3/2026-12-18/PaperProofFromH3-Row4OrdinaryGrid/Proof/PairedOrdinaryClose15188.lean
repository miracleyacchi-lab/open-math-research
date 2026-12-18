import PairedTaggedClose188
import PairedThirdBridge188
import PairedPhysical15188
import PairedOrdinaryMiddle15188
import PairedOrdinaryComboRows15188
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
private theorem ordinary15_unit_receipt (i : Fin 34) :
    rawReceipt15 (midUnitSlots15 i)=(unit15MiddleLabels i).map some := by
  fin_cases i <;> decide +kernel

private theorem ordinary15_unit_tag (i : Fin 34) (j : Fin 27) :
    rawMiddle15 (midUnitSlots15 i) j=some (midUnit15.labels i j) := by
  have hjL : j.val<(unit15MiddleLabels i).length :=
    Nat.lt_of_lt_of_eq j.isLt (unit15OK i).length_eq.symm
  have hjR : j.val<(rawReceipt15 (midUnitSlots15 i)).length :=
    Nat.lt_of_lt_of_eq j.isLt (rawCheck15 (midUnitSlots15 i)).1.symm
  have h := congrArg (fun l : List (Option ℕ) => l[j.val]?) (ordinary15_unit_receipt i)
  simp only [List.getElem?_map,List.getElem?_eq_getElem hjR,
    List.getElem?_eq_getElem hjL,Option.map_some] at h
  have he : rawEntry188 15 rawReceipt15 labels15 rawCheck15 (midUnitSlots15 i) j=
      some (unit15MiddleLabels i)[j.val] :=
    Option.some.inj h
  unfold rawMiddle15 rawMiddle188
  rw [he]
  apply congrArg some
  apply Fin.ext
  exact Nat.mod_eq_of_lt (unitList_get (unit15OK i) j).1

set_option maxHeartbeats 2000000 in
private theorem ordinary15_bank_tag (i : Fin 10) :
    ∀ u : BankIndex (bank15 i), rawMiddle15 (bankSlots15 i) (bank15Order i u) =
      bankRawLabel (bank15OK i) u := by
  fin_cases i <;> decide +kernel

private theorem ordinary15_readback (x : RawVar 689 71 → ℂ)
    (s : Fin 44) (j : Fin 27) (l : Fin 689) (h : rawMiddle15 s j=some l) :
    middleRows15 x s j = middleRaw x l := by
  have hs := middle15_slot_readback s
  cases hi : decodeMiddle15 s with
  | inl i =>
    rw [hi] at hs
    change midUnitSlots15 i = s at hs
    have he := ordinary15_unit_tag i j
    rw [hs,h] at he
    rw [middleRows15,hi,Sum.elim_inl,←Option.some.inj he]
  | inr i =>
    rw [hi] at hs
    change bankSlots15 i = s at hs
    have hh := ordinary15_bank_tag i ((bank15Order i).symm j)
    rw [(bank15Order i).apply_symm_apply,hs,h] at hh
    rw [middleRows15,hi,Sum.elim_inr]
    exact bank_raw_label_eval _ _ _ _ _ hh.symm

private theorem ordinary15_combo (x : RawVar 689 71 → ℂ) (z : ListOf 689 131)
    (hx : ChartsAt roster next (midFramesFor188 15) x)
    (s : Fin 44) (j : Fin 27) (h : rawMiddle15 s j=none) :
    box (axis (15:Fin 16)) (middleRows15 x s j) (z (mark15 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  have hs := middle15_slot_readback s
  cases hi : decodeMiddle15 s with
  | inl i =>
    rw [hi] at hs
    change midUnitSlots15 i = s at hs
    have he := ordinary15_unit_tag i j
    rw [hs,h] at he
    contradiction
  | inr i =>
    rw [hi] at hs
    change bankSlots15 i = s at hs
    have hh := ordinary15_bank_tag i ((bank15Order i).symm j)
    rw [(bank15Order i).apply_symm_apply,hs,h] at hh
    generalize hk : (bank15Order i).symm j = k at hh
    rcases k with (k|k)|(k|k)
    · simp [bankRawLabel] at hh
    · exact middleRows15_bank_combo_origin x z hx s i hi j k hk
    · simp [bankRawLabel] at hh
    · simp [bankRawLabel] at hh

theorem ordinary_receiver15 :
    Nonempty (PairedReceiptCertificate (b:=71) (c:=131)
      roster next (withSplitAddress roster coreWidth tailWidth ink) (15 : Fin 16)) := by
  refine paired_certificate_of_tagged_middle roster next noFixed _
    (midFramesFor188 15)
    (show Fin 87 ⊕ Fin 44 ≃ Fin 131 from finSumFinEquiv)
    mark15 (data15.slot (by decide +kernel)) incomingFits
    (data15.mark_exterior checks15 roster (by intro u j; rfl))
    (data15.mark_fits checks15 (by decide +kernel))
    middleMatrix15 middleRows15 middle15_local
    (fun x _ => middleRows15_project x) rawMiddle15 ordinary15_readback
    (fun x z hx s j l h => raw_origin15 (middleRaw x) z (middleChart roster (midFramesFor188 15) x)
      hx.1 hx.2 s j h) ordinary15_combo

#print axioms ordinary_receiver15
end
end RectangularH3.SmallWide.Paired186.Ordinary
