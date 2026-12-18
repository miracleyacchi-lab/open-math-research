import PairedComboPhysical188
import PairedBankRaw187
import PairedOrdinaryMiddle1188
import PairedOrdinaryThird1187

namespace RectangularH3.SmallWide.Paired186.Ordinary
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split172 RectangularH3.SmallWide.Split186
noncomputable section

private def combo1TailIndex (i : Fin 17) : ℕ :=
  (#[0,1,2,3,4,5,12,15,14,15,8,9,10,11,12,13,7] : Array ℕ)[i.val]!

private def combo1Band (i : Fin 17) : TailBand 71 mass next coreWidth tailWidth :=
  ⟨bank1Donor i,mass (bank1Donor i) - (71-mass (next (bank1Donor i))),
    by fin_cases i <;> decide,by fin_cases i <;> decide,by fin_cases i <;> decide⟩

private theorem combo1_aligned (i : Fin 17) :
    TailAligned (combo1Band i) (bank1E i) := by
  fin_cases i <;> intro j _hj <;> rfl

private theorem combo1_tail_bound (i : Fin 17) :
    combo1TailIndex i < tailWidth (bank1Donor i) := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 3500000 in
private theorem combo1_survival (i : Fin 17) (j : Fin (bank1 i).survivors.length) :
    combo1TailIndex i ≤ (survivorsEmb (bank1OK i) j).val := by
  fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxHeartbeats 3500000 in
private theorem combo1_exact_mark (i : Fin 17) (j : Fin (bank1 i).survivors.length) :
    (Paired187.Ordinary.mark1 (bankSlots1 i) (bank1Order i (.inl (.inr j)))).val =
      start (bank1Donor i)+coreWidth (bank1Donor i)+combo1TailIndex i := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem combo1_receives (i : Fin 17) :
    ink (bank1Donor i) (tailEval (combo1Band i) ⟨combo1TailIndex i,combo1_tail_bound i⟩)=1 := by
  fin_cases i <;> decide +kernel

/-- Actual mixed-seat survivor in exact forward archive column order. -/
theorem ordinary_combo_bank1_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 1) x)
    (i : Fin 17) (j : Fin (bank1 i).survivors.length) :
    box (axis (1:Fin 16))
      (fun k => eval x (nestedRow (frozenLabels (bank1OK i))
         (bank1S i) (bank1E i) (unitsEmb (bank1OK i)) (survivorsEmb (bank1OK i)) (bank1 i).cutoff
         (.inl (.inr j)) k))
      (z (Paired187.Ordinary.mark1 (bankSlots1 i) (bank1Order i (.inl (.inr j))))) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  rw [bank1_core]
  exact combo_from_labels188 (midFramesFor188 1) 1 (combo1Band i)
    (by fin_cases i <;> decide)
    (frozenLabels (bank1OK i)) (bank1_donor i) (bank1_successor i)
    (bank1S i) rfl (bank1E i) (combo1_aligned i)
    (unitsEmb (bank1OK i)) (survivorsEmb (bank1OK i)) x z hx _ j
    ⟨combo1TailIndex i,combo1_tail_bound i⟩ (combo1_survival i j)
    (combo1_exact_mark i j) (combo1_receives i)

/-- Read the same survivor from the rank matrix's inverse receipt permutation. -/
theorem middleRows1_bank_combo_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 1) x)
    (s : Fin 45) (i : Fin 17) (hi : decodeMiddle1 s = .inr i) (j : Fin 28)
    (k : Fin (bank1 i).survivors.length)
    (hk : (bank1Order i).symm j = .inl (.inr k)) :
    box (axis (1:Fin 16)) (middleRows1 x s j) (z (Paired187.Ordinary.mark1 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  have hs := middle1_slot_readback s
  rw [hi] at hs
  change bankSlots1 i = s at hs
  have h := ordinary_combo_bank1_origin x z hx i k
  have hj : bank1Order i (.inl (.inr k)) = j := by
    rw [← hk,(bank1Order i).apply_symm_apply]
  rw [hs,hj] at h
  rw [middleRows1,hi,Sum.elim_inr,hk]
  exact h

#print axioms middleRows1_bank_combo_origin
theorem middleRows1_bank_combo_of_none_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 1) x)
    (s : Fin 45) (i : Fin 17) (hi : decodeMiddle1 s = .inr i) (j : Fin 28)
    (hn : bankRawLabel (bank1OK i) ((bank1Order i).symm j) = none) :
    box (axis (1:Fin 16)) (middleRows1 x s j) (z (Paired187.Ordinary.mark1 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  generalize hk : (bank1Order i).symm j = k at hn
  rcases k with (k|k)|(k|k)
  · simp [bankRawLabel] at hn
  · exact middleRows1_bank_combo_origin x z hx s i hi j k hk
  · simp [bankRawLabel] at hn
  · simp [bankRawLabel] at hn

#print axioms middleRows1_bank_combo_of_none_origin
#print axioms ordinary_combo_bank1_origin
end
end RectangularH3.SmallWide.Paired186.Ordinary
