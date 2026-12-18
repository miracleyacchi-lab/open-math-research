import PairedComboReadback187
import PairedOrdinaryFrames0187
import PairedOrdinaryMiddle0187

namespace RectangularH3.SmallWide.Paired186.Ordinary
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split172 RectangularH3.SmallWide.Split186
noncomputable section

abbrev comboTail13 : TailBand 71 mass next coreWidth tailWidth :=
  ⟨13,15,by decide,by decide,by decide⟩
abbrev comboTail14 : TailBand 71 mass next coreWidth tailWidth :=
  ⟨14,16,by decide,by decide,by decide⟩

private theorem combo0_from_labels
    {u v o i : ℕ} (q : TailBand 71 mass next coreWidth tailWidth)
    (hq : tailWidth q.owner≤q.d)
    (B : Labels 689 (mass q.owner) (mass (next q.owner)) 43 o i)
    (hd : B.donor=lab roster q.owner) (hs : B.successor=lab roster (next q.owner))
    (S : Fin (mass (next q.owner)) ⊕ Fin (71-mass (next q.owner)) ≃ Fin 71)
    (hS : S=midFrames0 (next q.owner))
    (E : FixedTailFrame q) (hE : TailAligned q E)
    (U : Fin u ↪ Fin (mass q.owner)) (V : Fin v ↪ Fin q.d)
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131)
    (hx : ChartsAt roster next midFrames0 x)
    (ev : Fin 689) (j : Fin v) (t : Fin (tailWidth q.owner))
    (hslot : t.val≤(V j).val) (hev : ev.val=start q.owner+coreWidth q.owner+t.val)
    (hpaint : ink q.owner (tailEval q t)=0) :
    box (axis (0:Fin 16))
      (fun k => eval x (nestedRow B S E U V (coreWidth q.owner) (.inl (.inr j)) k)) (z ev) ∈
        sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  let H := middleChart roster midFrames0 x (next q.owner)
  have hh : H=literalHeadQuotient S (labels (middleRaw x) (lab roster (next q.owner))) := by
    change middleChart roster midFrames0 x (next q.owner)=_
    have hl : (markRows (b:=71) (lab roster (next q.owner))).map (eval x) =
        labels (middleRaw x) (lab roster (next q.owner)) :=
      evalMarkRows (lab roster (next q.owner)) (middleRaw x)
    rw [middleChart,middlePoly,eval_polyHead,hl,hS]
  rw [fixed_core_nested_eval roster q B hd hs S E U V x H hh j]
  change box (axis (0:Fin 16)) (fixedCoreMid roster q E (middleRaw x) H (V j)) (z ev) ∈
    sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z
  refine fixed_tail_core_receipt_origin roster ink q hq 0 (start q.owner) (fun _ => rfl)
    (middleRaw x) z H (hx.1 (next q.owner)) E hE ev t.val (V j).val t.isLt
    (V j).isLt hslot hev ?_
  intro l hl
  have he : l=tailEval q t := Fin.ext hl
  rwa [he]

set_option maxHeartbeats 4000000 in
/-- Exact masked combination columns in all twelve mixed seats;
the bank is traversed forward, so the receipt lookup uses no inverse choice. -/
theorem ordinary_combo_bank0_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next midFrames0 x)
    (i : Fin 12) (j : Fin (bank0 i).survivors.length) :
    box (axis (0:Fin 16))
      (fun k => eval x (nestedRow (frozenLabels (bank0OK i))
         (bank0S frame14 frame15 i) (bank0E (finSumFinEquiv : DonorFrame13) (finSumFinEquiv : DonorFrame14) i)
         (unitsEmb (bank0OK i)) (survivorsEmb (bank0OK i)) (bank0 i).cutoff
         (.inl (.inr j)) k))
      (z (mark0 (bankSlots0 i) (bank0Order i (.inl (.inr j))))) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  revert j
  fin_cases i
  · intro j
    refine combo0_from_labels comboTail14 (by decide) (frozenLabels (bank0OK (0:Fin 12)))
      rfl rfl (bank0S frame14 frame15 (0:Fin 12)) ?_ (bank0E (finSumFinEquiv : DonorFrame13) (finSumFinEquiv : DonorFrame14) (0:Fin 12))
      (fun _ _ => rfl) (unitsEmb (bank0OK (0:Fin 12))) (survivorsEmb (bank0OK (0:Fin 12)))
      x z hx _ j ⟨0,by decide⟩ ?_ ?_ (by decide +kernel)
    · change frame15=midFrames0 15; exact midFrames0_at15.symm
    · fin_cases j <;> decide +kernel
    · fin_cases j <;> decide +kernel
  · intro j
    refine combo0_from_labels comboTail14 (by decide) (frozenLabels (bank0OK (1:Fin 12)))
      rfl rfl (bank0S frame14 frame15 (1:Fin 12)) ?_ (bank0E (finSumFinEquiv : DonorFrame13) (finSumFinEquiv : DonorFrame14) (1:Fin 12))
      (fun _ _ => rfl) (unitsEmb (bank0OK (1:Fin 12))) (survivorsEmb (bank0OK (1:Fin 12)))
      x z hx _ j ⟨1,by decide⟩ ?_ ?_ (by decide +kernel)
    · change frame15=midFrames0 15; exact midFrames0_at15.symm
    · fin_cases j <;> decide +kernel
    · fin_cases j <;> decide +kernel
  · intro j
    refine combo0_from_labels comboTail14 (by decide) (frozenLabels (bank0OK (2:Fin 12)))
      rfl rfl (bank0S frame14 frame15 (2:Fin 12)) ?_ (bank0E (finSumFinEquiv : DonorFrame13) (finSumFinEquiv : DonorFrame14) (2:Fin 12))
      (fun _ _ => rfl) (unitsEmb (bank0OK (2:Fin 12))) (survivorsEmb (bank0OK (2:Fin 12)))
      x z hx _ j ⟨2,by decide⟩ ?_ ?_ (by decide +kernel)
    · change frame15=midFrames0 15; exact midFrames0_at15.symm
    · fin_cases j <;> decide +kernel
    · fin_cases j <;> decide +kernel
  · intro j
    refine combo0_from_labels comboTail14 (by decide) (frozenLabels (bank0OK (3:Fin 12)))
      rfl rfl (bank0S frame14 frame15 (3:Fin 12)) ?_ (bank0E (finSumFinEquiv : DonorFrame13) (finSumFinEquiv : DonorFrame14) (3:Fin 12))
      (fun _ _ => rfl) (unitsEmb (bank0OK (3:Fin 12))) (survivorsEmb (bank0OK (3:Fin 12)))
      x z hx _ j ⟨3,by decide⟩ ?_ ?_ (by decide +kernel)
    · change frame15=midFrames0 15; exact midFrames0_at15.symm
    · fin_cases j <;> decide +kernel
    · fin_cases j <;> decide +kernel
  · intro j
    refine combo0_from_labels comboTail14 (by decide) (frozenLabels (bank0OK (4:Fin 12)))
      rfl rfl (bank0S frame14 frame15 (4:Fin 12)) ?_ (bank0E (finSumFinEquiv : DonorFrame13) (finSumFinEquiv : DonorFrame14) (4:Fin 12))
      (fun _ _ => rfl) (unitsEmb (bank0OK (4:Fin 12))) (survivorsEmb (bank0OK (4:Fin 12)))
      x z hx _ j ⟨4,by decide⟩ ?_ ?_ (by decide +kernel)
    · change frame15=midFrames0 15; exact midFrames0_at15.symm
    · fin_cases j <;> decide +kernel
    · fin_cases j <;> decide +kernel
  · intro j
    refine combo0_from_labels comboTail14 (by decide) (frozenLabels (bank0OK (5:Fin 12)))
      rfl rfl (bank0S frame14 frame15 (5:Fin 12)) ?_ (bank0E (finSumFinEquiv : DonorFrame13) (finSumFinEquiv : DonorFrame14) (5:Fin 12))
      (fun _ _ => rfl) (unitsEmb (bank0OK (5:Fin 12))) (survivorsEmb (bank0OK (5:Fin 12)))
      x z hx _ j ⟨5,by decide⟩ ?_ ?_ (by decide +kernel)
    · change frame15=midFrames0 15; exact midFrames0_at15.symm
    · fin_cases j <;> decide +kernel
    · fin_cases j <;> decide +kernel
  · intro j
    refine combo0_from_labels comboTail14 (by decide) (frozenLabels (bank0OK (6:Fin 12)))
      rfl rfl (bank0S frame14 frame15 (6:Fin 12)) ?_ (bank0E (finSumFinEquiv : DonorFrame13) (finSumFinEquiv : DonorFrame14) (6:Fin 12))
      (fun _ _ => rfl) (unitsEmb (bank0OK (6:Fin 12))) (survivorsEmb (bank0OK (6:Fin 12)))
      x z hx _ j ⟨6,by decide⟩ ?_ ?_ (by decide +kernel)
    · change frame15=midFrames0 15; exact midFrames0_at15.symm
    · fin_cases j <;> decide +kernel
    · fin_cases j <;> decide +kernel
  · intro j
    refine combo0_from_labels comboTail13 (by decide) (frozenLabels (bank0OK (7:Fin 12)))
      rfl rfl (bank0S frame14 frame15 (7:Fin 12)) ?_ (bank0E (finSumFinEquiv : DonorFrame13) (finSumFinEquiv : DonorFrame14) (7:Fin 12))
      (fun _ _ => rfl) (unitsEmb (bank0OK (7:Fin 12))) (survivorsEmb (bank0OK (7:Fin 12)))
      x z hx _ j ⟨10,by decide⟩ ?_ ?_ (by decide +kernel)
    · change frame14=midFrames0 14; exact midFrames0_at14.symm
    · fin_cases j <;> decide +kernel
    · fin_cases j <;> decide +kernel
  · intro j
    refine combo0_from_labels comboTail13 (by decide) (frozenLabels (bank0OK (8:Fin 12)))
      rfl rfl (bank0S frame14 frame15 (8:Fin 12)) ?_ (bank0E (finSumFinEquiv : DonorFrame13) (finSumFinEquiv : DonorFrame14) (8:Fin 12))
      (fun _ _ => rfl) (unitsEmb (bank0OK (8:Fin 12))) (survivorsEmb (bank0OK (8:Fin 12)))
      x z hx _ j ⟨11,by decide⟩ ?_ ?_ (by decide +kernel)
    · change frame14=midFrames0 14; exact midFrames0_at14.symm
    · fin_cases j <;> decide +kernel
    · fin_cases j <;> decide +kernel
  · intro j
    refine combo0_from_labels comboTail13 (by decide) (frozenLabels (bank0OK (9:Fin 12)))
      rfl rfl (bank0S frame14 frame15 (9:Fin 12)) ?_ (bank0E (finSumFinEquiv : DonorFrame13) (finSumFinEquiv : DonorFrame14) (9:Fin 12))
      (fun _ _ => rfl) (unitsEmb (bank0OK (9:Fin 12))) (survivorsEmb (bank0OK (9:Fin 12)))
      x z hx _ j ⟨12,by decide⟩ ?_ ?_ (by decide +kernel)
    · change frame14=midFrames0 14; exact midFrames0_at14.symm
    · fin_cases j <;> decide +kernel
    · fin_cases j <;> decide +kernel
  · intro j
    refine combo0_from_labels comboTail13 (by decide) (frozenLabels (bank0OK (10:Fin 12)))
      rfl rfl (bank0S frame14 frame15 (10:Fin 12)) ?_ (bank0E (finSumFinEquiv : DonorFrame13) (finSumFinEquiv : DonorFrame14) (10:Fin 12))
      (fun _ _ => rfl) (unitsEmb (bank0OK (10:Fin 12))) (survivorsEmb (bank0OK (10:Fin 12)))
      x z hx _ j ⟨13,by decide⟩ ?_ ?_ (by decide +kernel)
    · change frame14=midFrames0 14; exact midFrames0_at14.symm
    · fin_cases j <;> decide +kernel
    · fin_cases j <;> decide +kernel
  · intro j
    refine combo0_from_labels comboTail13 (by decide) (frozenLabels (bank0OK (11:Fin 12)))
      rfl rfl (bank0S frame14 frame15 (11:Fin 12)) ?_ (bank0E (finSumFinEquiv : DonorFrame13) (finSumFinEquiv : DonorFrame14) (11:Fin 12))
      (fun _ _ => rfl) (unitsEmb (bank0OK (11:Fin 12))) (survivorsEmb (bank0OK (11:Fin 12)))
      x z hx _ j ⟨8,by decide⟩ ?_ ?_ (by decide +kernel)
    · change frame14=midFrames0 14; exact midFrames0_at14.symm
    · fin_cases j <;> decide +kernel
    · fin_cases j <;> decide +kernel

#print axioms ordinary_combo_bank0_origin
end
end RectangularH3.SmallWide.Paired186.Ordinary
