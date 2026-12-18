import PairedTaggedClose188
import PairedThirdBridge188
import PairedPhysical14188
import PairedOrdinaryMiddle14188
import PairedOrdinaryComboRows14188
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
private theorem ordinary14_unit_receipt (i : Fin 28) :
    rawReceipt14 (midUnitSlots14 i)=(unit14MiddleLabels i).map some := by
  fin_cases i <;> decide +kernel

private theorem ordinary14_unit_tag (i : Fin 28) (j : Fin 28) :
    rawMiddle14 (midUnitSlots14 i) j=some (midUnit14.labels i j) := by
  have hjL : j.val<(unit14MiddleLabels i).length :=
    Nat.lt_of_lt_of_eq j.isLt (unit14OK i).length_eq.symm
  have hjR : j.val<(rawReceipt14 (midUnitSlots14 i)).length :=
    Nat.lt_of_lt_of_eq j.isLt (rawCheck14 (midUnitSlots14 i)).1.symm
  have h := congrArg (fun l : List (Option ℕ) => l[j.val]?) (ordinary14_unit_receipt i)
  simp only [List.getElem?_map,List.getElem?_eq_getElem hjR,
    List.getElem?_eq_getElem hjL,Option.map_some] at h
  have he : rawEntry188 14 rawReceipt14 labels14 rawCheck14 (midUnitSlots14 i) j=
      some (unit14MiddleLabels i)[j.val] :=
    Option.some.inj h
  unfold rawMiddle14 rawMiddle188
  rw [he]
  apply congrArg some
  apply Fin.ext
  exact Nat.mod_eq_of_lt (unitList_get (unit14OK i) j).1

set_option maxHeartbeats 2000000 in
private theorem ordinary14_bank_tag (i : Fin 17) :
    ∀ u : BankIndex (bank14 i), rawMiddle14 (bankSlots14 i) (bank14Order i u) =
      bankRawLabel (bank14OK i) u := by
  fin_cases i <;> decide +kernel

private theorem ordinary14_readback (x : RawVar 689 71 → ℂ)
    (s : Fin 45) (j : Fin 28) (l : Fin 689) (h : rawMiddle14 s j=some l) :
    middleRows14 x s j = middleRaw x l := by
  have hs := middle14_slot_readback s
  cases hi : decodeMiddle14 s with
  | inl i =>
    rw [hi] at hs
    change midUnitSlots14 i = s at hs
    have he := ordinary14_unit_tag i j
    rw [hs,h] at he
    rw [middleRows14,hi,Sum.elim_inl,←Option.some.inj he]
  | inr i =>
    rw [hi] at hs
    change bankSlots14 i = s at hs
    have hh := ordinary14_bank_tag i ((bank14Order i).symm j)
    rw [(bank14Order i).apply_symm_apply,hs,h] at hh
    rw [middleRows14,hi,Sum.elim_inr]
    exact bank_raw_label_eval _ _ _ _ _ hh.symm

private theorem ordinary14_combo (x : RawVar 689 71 → ℂ) (z : ListOf 689 131)
    (hx : ChartsAt roster next (midFramesFor188 14) x)
    (s : Fin 45) (j : Fin 28) (h : rawMiddle14 s j=none) :
    box (axis (14:Fin 16)) (middleRows14 x s j) (z (mark14 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  have hs := middle14_slot_readback s
  cases hi : decodeMiddle14 s with
  | inl i =>
    rw [hi] at hs
    change midUnitSlots14 i = s at hs
    have he := ordinary14_unit_tag i j
    rw [hs,h] at he
    contradiction
  | inr i =>
    rw [hi] at hs
    change bankSlots14 i = s at hs
    have hh := ordinary14_bank_tag i ((bank14Order i).symm j)
    rw [(bank14Order i).apply_symm_apply,hs,h] at hh
    generalize hk : (bank14Order i).symm j = k at hh
    rcases k with (k|k)|(k|k)
    · simp [bankRawLabel] at hh
    · exact middleRows14_bank_combo_origin x z hx s i hi j k hk
    · simp [bankRawLabel] at hh
    · simp [bankRawLabel] at hh

theorem ordinary_receiver14 :
    Nonempty (PairedReceiptCertificate (b:=71) (c:=131)
      roster next (withSplitAddress roster coreWidth tailWidth ink) (14 : Fin 16)) := by
  refine paired_certificate_of_tagged_middle roster next noFixed _
    (midFramesFor188 14)
    (show Fin 86 ⊕ Fin 45 ≃ Fin 131 from finSumFinEquiv)
    mark14 (data14.slot (by decide +kernel)) incomingFits
    (data14.mark_exterior checks14 roster (by intro u j; rfl))
    (data14.mark_fits checks14 (by decide +kernel))
    middleMatrix14 middleRows14 middle14_local
    (fun x _ => middleRows14_project x) rawMiddle14 ordinary14_readback
    (fun x z hx s j l h => raw_origin14 (middleRaw x) z (middleChart roster (midFramesFor188 14) x)
      hx.1 hx.2 s j h) ordinary14_combo

#print axioms ordinary_receiver14
end
end RectangularH3.SmallWide.Paired186.Ordinary
