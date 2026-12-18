import PairedTaggedClose188
import PairedThirdBridge188
import PairedPhysical12188
import PairedOrdinaryMiddle12188
import PairedOrdinaryComboRows12188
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
private theorem ordinary12_unit_receipt (i : Fin 28) :
    rawReceipt12 (midUnitSlots12 i)=(unit12MiddleLabels i).map some := by
  fin_cases i <;> decide +kernel

private theorem ordinary12_unit_tag (i : Fin 28) (j : Fin 28) :
    rawMiddle12 (midUnitSlots12 i) j=some (midUnit12.labels i j) := by
  have hjL : j.val<(unit12MiddleLabels i).length :=
    Nat.lt_of_lt_of_eq j.isLt (unit12OK i).length_eq.symm
  have hjR : j.val<(rawReceipt12 (midUnitSlots12 i)).length :=
    Nat.lt_of_lt_of_eq j.isLt (rawCheck12 (midUnitSlots12 i)).1.symm
  have h := congrArg (fun l : List (Option ℕ) => l[j.val]?) (ordinary12_unit_receipt i)
  simp only [List.getElem?_map,List.getElem?_eq_getElem hjR,
    List.getElem?_eq_getElem hjL,Option.map_some] at h
  have he : rawEntry188 12 rawReceipt12 labels12 rawCheck12 (midUnitSlots12 i) j=
      some (unit12MiddleLabels i)[j.val] :=
    Option.some.inj h
  unfold rawMiddle12 rawMiddle188
  rw [he]
  apply congrArg some
  apply Fin.ext
  exact Nat.mod_eq_of_lt (unitList_get (unit12OK i) j).1

set_option maxHeartbeats 2000000 in
private theorem ordinary12_bank_tag (i : Fin 17) :
    ∀ u : BankIndex (bank12 i), rawMiddle12 (bankSlots12 i) (bank12Order i u) =
      bankRawLabel (bank12OK i) u := by
  fin_cases i <;> decide +kernel

private theorem ordinary12_readback (x : RawVar 689 71 → ℂ)
    (s : Fin 45) (j : Fin 28) (l : Fin 689) (h : rawMiddle12 s j=some l) :
    middleRows12 x s j = middleRaw x l := by
  have hs := middle12_slot_readback s
  cases hi : decodeMiddle12 s with
  | inl i =>
    rw [hi] at hs
    change midUnitSlots12 i = s at hs
    have he := ordinary12_unit_tag i j
    rw [hs,h] at he
    rw [middleRows12,hi,Sum.elim_inl,←Option.some.inj he]
  | inr i =>
    rw [hi] at hs
    change bankSlots12 i = s at hs
    have hh := ordinary12_bank_tag i ((bank12Order i).symm j)
    rw [(bank12Order i).apply_symm_apply,hs,h] at hh
    rw [middleRows12,hi,Sum.elim_inr]
    exact bank_raw_label_eval _ _ _ _ _ hh.symm

private theorem ordinary12_combo (x : RawVar 689 71 → ℂ) (z : ListOf 689 131)
    (hx : ChartsAt roster next (midFramesFor188 12) x)
    (s : Fin 45) (j : Fin 28) (h : rawMiddle12 s j=none) :
    box (axis (12:Fin 16)) (middleRows12 x s j) (z (mark12 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  have hs := middle12_slot_readback s
  cases hi : decodeMiddle12 s with
  | inl i =>
    rw [hi] at hs
    change midUnitSlots12 i = s at hs
    have he := ordinary12_unit_tag i j
    rw [hs,h] at he
    contradiction
  | inr i =>
    rw [hi] at hs
    change bankSlots12 i = s at hs
    have hh := ordinary12_bank_tag i ((bank12Order i).symm j)
    rw [(bank12Order i).apply_symm_apply,hs,h] at hh
    generalize hk : (bank12Order i).symm j = k at hh
    rcases k with (k|k)|(k|k)
    · simp [bankRawLabel] at hh
    · exact middleRows12_bank_combo_origin x z hx s i hi j k hk
    · simp [bankRawLabel] at hh
    · simp [bankRawLabel] at hh

theorem ordinary_receiver12 :
    Nonempty (PairedReceiptCertificate (b:=71) (c:=131)
      roster next (withSplitAddress roster coreWidth tailWidth ink) (12 : Fin 16)) := by
  refine paired_certificate_of_tagged_middle roster next noFixed _
    (midFramesFor188 12)
    (show Fin 86 ⊕ Fin 45 ≃ Fin 131 from finSumFinEquiv)
    mark12 (data12.slot (by decide +kernel)) incomingFits
    (data12.mark_exterior checks12 roster (by intro u j; rfl))
    (data12.mark_fits checks12 (by decide +kernel))
    middleMatrix12 middleRows12 middle12_local
    (fun x _ => middleRows12_project x) rawMiddle12 ordinary12_readback
    (fun x z hx s j l h => raw_origin12 (middleRaw x) z (middleChart roster (midFramesFor188 12) x)
      hx.1 hx.2 s j h) ordinary12_combo

#print axioms ordinary_receiver12
end
end RectangularH3.SmallWide.Paired186.Ordinary
