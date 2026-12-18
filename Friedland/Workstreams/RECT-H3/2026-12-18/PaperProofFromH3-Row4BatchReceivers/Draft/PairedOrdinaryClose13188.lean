import PairedTaggedClose188
import PairedThirdBridge188
import PairedPhysical13188
import PairedOrdinaryMiddle13188
import PairedOrdinaryComboRows13188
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
private theorem ordinary13_unit_receipt (i : Fin 28) :
    rawReceipt13 (midUnitSlots13 i)=(unit13MiddleLabels i).map some := by
  fin_cases i <;> decide +kernel

private theorem ordinary13_unit_tag (i : Fin 28) (j : Fin 28) :
    rawMiddle13 (midUnitSlots13 i) j=some (midUnit13.labels i j) := by
  have hjL : j.val<(unit13MiddleLabels i).length :=
    Nat.lt_of_lt_of_eq j.isLt (unit13OK i).length_eq.symm
  have hjR : j.val<(rawReceipt13 (midUnitSlots13 i)).length :=
    Nat.lt_of_lt_of_eq j.isLt (rawCheck13 (midUnitSlots13 i)).1.symm
  have h := congrArg (fun l : List (Option ℕ) => l[j.val]?) (ordinary13_unit_receipt i)
  simp only [List.getElem?_map,List.getElem?_eq_getElem hjR,
    List.getElem?_eq_getElem hjL,Option.map_some] at h
  have he : rawEntry188 13 rawReceipt13 labels13 rawCheck13 (midUnitSlots13 i) j=
      some (unit13MiddleLabels i)[j.val] :=
    Option.some.inj h
  unfold rawMiddle13 rawMiddle188
  rw [he]
  apply congrArg some
  apply Fin.ext
  exact Nat.mod_eq_of_lt (unitList_get (unit13OK i) j).1

set_option maxHeartbeats 2000000 in
private theorem ordinary13_bank_tag (i : Fin 17) :
    ∀ u : BankIndex (bank13 i), rawMiddle13 (bankSlots13 i) (bank13Order i u) =
      bankRawLabel (bank13OK i) u := by
  fin_cases i <;> decide +kernel

private theorem ordinary13_readback (x : RawVar 689 71 → ℂ)
    (s : Fin 45) (j : Fin 28) (l : Fin 689) (h : rawMiddle13 s j=some l) :
    middleRows13 x s j = middleRaw x l := by
  have hs := middle13_slot_readback s
  cases hi : decodeMiddle13 s with
  | inl i =>
    rw [hi] at hs
    change midUnitSlots13 i = s at hs
    have he := ordinary13_unit_tag i j
    rw [hs,h] at he
    rw [middleRows13,hi,Sum.elim_inl,←Option.some.inj he]
  | inr i =>
    rw [hi] at hs
    change bankSlots13 i = s at hs
    have hh := ordinary13_bank_tag i ((bank13Order i).symm j)
    rw [(bank13Order i).apply_symm_apply,hs,h] at hh
    rw [middleRows13,hi,Sum.elim_inr]
    exact bank_raw_label_eval _ _ _ _ _ hh.symm

private theorem ordinary13_combo (x : RawVar 689 71 → ℂ) (z : ListOf 689 131)
    (hx : ChartsAt roster next (midFramesFor188 13) x)
    (s : Fin 45) (j : Fin 28) (h : rawMiddle13 s j=none) :
    box (axis (13:Fin 16)) (middleRows13 x s j) (z (mark13 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  have hs := middle13_slot_readback s
  cases hi : decodeMiddle13 s with
  | inl i =>
    rw [hi] at hs
    change midUnitSlots13 i = s at hs
    have he := ordinary13_unit_tag i j
    rw [hs,h] at he
    contradiction
  | inr i =>
    rw [hi] at hs
    change bankSlots13 i = s at hs
    have hh := ordinary13_bank_tag i ((bank13Order i).symm j)
    rw [(bank13Order i).apply_symm_apply,hs,h] at hh
    generalize hk : (bank13Order i).symm j = k at hh
    rcases k with (k|k)|(k|k)
    · simp [bankRawLabel] at hh
    · exact middleRows13_bank_combo_origin x z hx s i hi j k hk
    · simp [bankRawLabel] at hh
    · simp [bankRawLabel] at hh

theorem ordinary_receiver13 :
    Nonempty (PairedReceiptCertificate (b:=71) (c:=131)
      roster next (withSplitAddress roster coreWidth tailWidth ink) (13 : Fin 16)) := by
  refine paired_certificate_of_tagged_middle roster next noFixed _
    (midFramesFor188 13)
    (show Fin 86 ⊕ Fin 45 ≃ Fin 131 from finSumFinEquiv)
    mark13 (data13.slot (by decide +kernel)) incomingFits
    (data13.mark_exterior checks13 roster (by intro u j; rfl))
    (data13.mark_fits checks13 (by decide +kernel))
    middleMatrix13 middleRows13 middle13_local
    (fun x _ => middleRows13_project x) rawMiddle13 ordinary13_readback
    (fun x z hx s j l h => raw_origin13 (middleRaw x) z (middleChart roster (midFramesFor188 13) x)
      hx.1 hx.2 s j h) ordinary13_combo

#print axioms ordinary_receiver13
end
end RectangularH3.SmallWide.Paired186.Ordinary
