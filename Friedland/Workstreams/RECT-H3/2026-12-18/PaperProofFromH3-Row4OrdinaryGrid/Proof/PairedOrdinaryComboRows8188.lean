import PairedComboPhysical188
import PairedBankRaw187
import PairedOrdinaryMiddle8188
import PairedOrdinaryThird8187

namespace RectangularH3.SmallWide.Paired186.Ordinary
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split172 RectangularH3.SmallWide.Split186
noncomputable section

private def combo8TailIndex (i : Fin 15) : ℕ :=
  (#[0,1,2,3,4,5,6,12,14,9,11,12,13,7,8] : Array ℕ)[i.val]!

private def combo8Band (i : Fin 15) : TailBand 71 mass next coreWidth tailWidth :=
  ⟨bank8Donor i,mass (bank8Donor i) - (71-mass (next (bank8Donor i))),
    by fin_cases i <;> decide,by fin_cases i <;> decide,by fin_cases i <;> decide⟩

private theorem combo8_aligned (i : Fin 15) :
    TailAligned (combo8Band i) (bank8E i) := by
  fin_cases i <;> intro j _hj <;> rfl

private theorem combo8_tail_bound (i : Fin 15) :
    combo8TailIndex i < tailWidth (bank8Donor i) := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 3500000 in
private theorem combo8_survival (i : Fin 15) (j : Fin (bank8 i).survivors.length) :
    combo8TailIndex i ≤ (survivorsEmb (bank8OK i) j).val := by
  fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxHeartbeats 3500000 in
private theorem combo8_exact_mark (i : Fin 15) (j : Fin (bank8 i).survivors.length) :
    (Paired187.Ordinary.mark8 (bankSlots8 i) (bank8Order i (.inl (.inr j)))).val =
      start (bank8Donor i)+coreWidth (bank8Donor i)+combo8TailIndex i := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem combo8_receives (i : Fin 15) :
    ink (bank8Donor i) (tailEval (combo8Band i) ⟨combo8TailIndex i,combo8_tail_bound i⟩)=8 := by
  fin_cases i <;> decide +kernel

/-- Actual mixed-seat survivor in exact forward archive column order. -/
theorem ordinary_combo_bank8_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 8) x)
    (i : Fin 15) (j : Fin (bank8 i).survivors.length) :
    box (axis (8:Fin 16))
      (fun k => eval x (nestedRow (frozenLabels (bank8OK i))
         (bank8S i) (bank8E i) (unitsEmb (bank8OK i)) (survivorsEmb (bank8OK i)) (bank8 i).cutoff
         (.inl (.inr j)) k))
      (z (Paired187.Ordinary.mark8 (bankSlots8 i) (bank8Order i (.inl (.inr j))))) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  rw [bank8_core]
  exact combo_from_labels188 (midFramesFor188 8) 8 (combo8Band i)
    (by fin_cases i <;> decide)
    (frozenLabels (bank8OK i)) (bank8_donor i) (bank8_successor i)
    (bank8S i) rfl (bank8E i) (combo8_aligned i)
    (unitsEmb (bank8OK i)) (survivorsEmb (bank8OK i)) x z hx _ j
    ⟨combo8TailIndex i,combo8_tail_bound i⟩ (combo8_survival i j)
    (combo8_exact_mark i j) (combo8_receives i)

/-- Read the same survivor from the rank matrix's inverse receipt permutation. -/
theorem middleRows8_bank_combo_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 8) x)
    (s : Fin 45) (i : Fin 15) (hi : decodeMiddle8 s = .inr i) (j : Fin 28)
    (k : Fin (bank8 i).survivors.length)
    (hk : (bank8Order i).symm j = .inl (.inr k)) :
    box (axis (8:Fin 16)) (middleRows8 x s j) (z (Paired187.Ordinary.mark8 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  have hs := middle8_slot_readback s
  rw [hi] at hs
  change bankSlots8 i = s at hs
  have h := ordinary_combo_bank8_origin x z hx i k
  have hj : bank8Order i (.inl (.inr k)) = j := by
    rw [← hk,(bank8Order i).apply_symm_apply]
  rw [hs,hj] at h
  rw [middleRows8,hi,Sum.elim_inr,hk]
  exact h

#print axioms middleRows8_bank_combo_origin
theorem middleRows8_bank_combo_of_none_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 8) x)
    (s : Fin 45) (i : Fin 15) (hi : decodeMiddle8 s = .inr i) (j : Fin 28)
    (hn : bankRawLabel (bank8OK i) ((bank8Order i).symm j) = none) :
    box (axis (8:Fin 16)) (middleRows8 x s j) (z (Paired187.Ordinary.mark8 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  generalize hk : (bank8Order i).symm j = k at hn
  rcases k with (k|k)|(k|k)
  · simp [bankRawLabel] at hn
  · exact middleRows8_bank_combo_origin x z hx s i hi j k hk
  · simp [bankRawLabel] at hn
  · simp [bankRawLabel] at hn

#print axioms middleRows8_bank_combo_of_none_origin
#print axioms ordinary_combo_bank8_origin
end
end RectangularH3.SmallWide.Paired186.Ordinary
