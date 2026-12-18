import PairedOrdinaryProject0187
import PairedOrdinaryBankTags0187
import PairedOrdinaryCombo0187
import PairedOrdinaryMiddleUnitBind187

namespace RectangularH3.SmallWide.Paired186.Ordinary
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split172 RectangularH3.SmallWide.Split186
noncomputable section

/-- Pure-seat half of the genuine-row goal. Its only external data
check compares two archived label tables in identical seat order. -/
theorem middleRows0_unit_origin
    (bind : ∀ i j, rawMiddle0 (midUnitSlots0 i) j = some (midUnit0.labels i j))
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next midFrames0 x)
    (s : Fin 44) (i : Fin 32) (hi : decodeMiddle0 s = .inl i) (j : Fin 28) :
    box (axis (0 : Fin 16)) (middleRows0 x s j) (z (mark0 s j)) ∈
      sameRaw roster next addr0 (middleRaw x) z := by
  have hs := middle0_slot_readback s
  rw [hi] at hs
  change midUnitSlots0 i = s at hs
  rw [middleRows0, hi, Sum.elim_inl]
  exact raw_origin0 (middleRaw x) z (middleChart roster midFrames0 x) hx.1 hx.2 s j
    (hs ▸ bind i j)

#print axioms middleRows0_unit_origin

theorem middleRows0_bank_raw_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next midFrames0 x)
    (s : Fin 44) (i : Fin 12) (hi : decodeMiddle0 s = .inr i) (j : Fin 28)
    {m : Fin 689} (hm : bankRawLabel (bank0OK i) ((bank0Order i).symm j) = some m) :
    box (axis (0 : Fin 16)) (middleRows0 x s j) (z (mark0 s j)) ∈
      sameRaw roster next addr0 (middleRaw x) z := by
  have hs := middle0_slot_readback s
  rw [hi] at hs
  change bankSlots0 i = s at hs
  have h := rawBank0_binding i ((bank0Order i).symm j)
  rw [(bank0Order i).apply_symm_apply,hs,hm] at h
  rw [middleRows0,hi,Sum.elim_inr,bank_raw_label_eval _ _ _ _ _ hm]
  exact raw_origin0 (middleRaw x) z (middleChart roster midFrames0 x) hx.1 hx.2 s j h

#print axioms middleRows0_bank_raw_origin

theorem receiver0_of_combination_origins
    (bind : ∀ i j, rawMiddle0 (midUnitSlots0 i) j = some (midUnit0.labels i j))
    (comb : ∀ (x : RawVar 689 71 → ℂ) (z : ListOf 689 131), ChartsAt roster next midFrames0 x →
      ∀ (s : Fin 44) (i : Fin 12), decodeMiddle0 s=.inr i → ∀ j : Fin 28,
        bankRawLabel (bank0OK i) ((bank0Order i).symm j)=none →
        box (axis (0:Fin 16)) (middleRows0 x s j) (z (mark0 s j)) ∈
          sameRaw roster next addr0 (middleRaw x) z) :
    Nonempty (PairedReceiptCertificate (b:=71) (c:=131) roster next addr0 (0:Fin 16)) := by
  apply receiver0_of_actual_origins
  intro x z hx s j
  cases hi : decodeMiddle0 s with
  | inl i => exact middleRows0_unit_origin bind x z hx s i hi j
  | inr i =>
    cases hh : bankRawLabel (bank0OK i) ((bank0Order i).symm j) with
    | none => exact comb x z hx s i hi j hh
    | some m => exact middleRows0_bank_raw_origin x z hx s i hi j hh

#print axioms receiver0_of_combination_origins

/-- The entire first receiver, including all physically masked columns,
for the exact 689-mark configuration family of (16,71,131). -/
theorem ordinary_receiver0 :
    Nonempty (PairedReceiptCertificate (b:=71) (c:=131) roster next addr0 (0 : Fin 16)) := by
  apply receiver0_of_combination_origins middle0_unit_raw
  intro x z hx s i hi j hh
  generalize hk : (bank0Order i).symm j = k at hh
  rcases k with (k|k)|(k|k)
  · simp [bankRawLabel] at hh
  · exact middleRows0_bank_combo_origin x z hx s i hi j k hk
  · simp [bankRawLabel] at hh
  · simp [bankRawLabel] at hh

#print axioms ordinary_receiver0
end
end RectangularH3.SmallWide.Paired186.Ordinary
