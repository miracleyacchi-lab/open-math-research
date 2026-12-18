import PairedComboPhysical188
import PairedBankRaw187
import PairedOrdinaryMiddle2188
import PairedOrdinaryThird2187

namespace RectangularH3.SmallWide.Paired186.Ordinary
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split172 RectangularH3.SmallWide.Split186
noncomputable section

private def combo2TailIndex (i : Fin 15) : ℕ :=
  (#[0,1,2,3,4,13,14,8,9,10,11,13,14,6,7] : Array ℕ)[i.val]!

private def combo2Band (i : Fin 15) : TailBand 71 mass next coreWidth tailWidth :=
  ⟨bank2Donor i,mass (bank2Donor i) - (71-mass (next (bank2Donor i))),
    by fin_cases i <;> decide,by fin_cases i <;> decide,by fin_cases i <;> decide⟩

private theorem combo2_aligned (i : Fin 15) :
    TailAligned (combo2Band i) (bank2E i) := by
  fin_cases i <;> intro j _hj <;> rfl

private theorem combo2_tail_bound (i : Fin 15) :
    combo2TailIndex i < tailWidth (bank2Donor i) := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 3500000 in
private theorem combo2_survival (i : Fin 15) (j : Fin (bank2 i).survivors.length) :
    combo2TailIndex i ≤ (survivorsEmb (bank2OK i) j).val := by
  fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxHeartbeats 3500000 in
private theorem combo2_exact_mark (i : Fin 15) (j : Fin (bank2 i).survivors.length) :
    (Paired187.Ordinary.mark2 (bankSlots2 i) (bank2Order i (.inl (.inr j)))).val =
      start (bank2Donor i)+coreWidth (bank2Donor i)+combo2TailIndex i := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem combo2_receives (i : Fin 15) :
    ink (bank2Donor i) (tailEval (combo2Band i) ⟨combo2TailIndex i,combo2_tail_bound i⟩)=2 := by
  fin_cases i <;> decide +kernel

/-- Actual mixed-seat survivor in exact forward archive column order. -/
theorem ordinary_combo_bank2_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 2) x)
    (i : Fin 15) (j : Fin (bank2 i).survivors.length) :
    box (axis (2:Fin 16))
      (fun k => eval x (nestedRow (frozenLabels (bank2OK i))
         (bank2S i) (bank2E i) (unitsEmb (bank2OK i)) (survivorsEmb (bank2OK i)) (bank2 i).cutoff
         (.inl (.inr j)) k))
      (z (Paired187.Ordinary.mark2 (bankSlots2 i) (bank2Order i (.inl (.inr j))))) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  rw [bank2_core]
  exact combo_from_labels188 (midFramesFor188 2) 2 (combo2Band i)
    (by fin_cases i <;> decide)
    (frozenLabels (bank2OK i)) (bank2_donor i) (bank2_successor i)
    (bank2S i) rfl (bank2E i) (combo2_aligned i)
    (unitsEmb (bank2OK i)) (survivorsEmb (bank2OK i)) x z hx _ j
    ⟨combo2TailIndex i,combo2_tail_bound i⟩ (combo2_survival i j)
    (combo2_exact_mark i j) (combo2_receives i)

/-- Read the same survivor from the rank matrix's inverse receipt permutation. -/
theorem middleRows2_bank_combo_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 2) x)
    (s : Fin 45) (i : Fin 15) (hi : decodeMiddle2 s = .inr i) (j : Fin 28)
    (k : Fin (bank2 i).survivors.length)
    (hk : (bank2Order i).symm j = .inl (.inr k)) :
    box (axis (2:Fin 16)) (middleRows2 x s j) (z (Paired187.Ordinary.mark2 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  have hs := middle2_slot_readback s
  rw [hi] at hs
  change bankSlots2 i = s at hs
  have h := ordinary_combo_bank2_origin x z hx i k
  have hj : bank2Order i (.inl (.inr k)) = j := by
    rw [← hk,(bank2Order i).apply_symm_apply]
  rw [hs,hj] at h
  rw [middleRows2,hi,Sum.elim_inr,hk]
  exact h

#print axioms middleRows2_bank_combo_origin
theorem middleRows2_bank_combo_of_none_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 2) x)
    (s : Fin 45) (i : Fin 15) (hi : decodeMiddle2 s = .inr i) (j : Fin 28)
    (hn : bankRawLabel (bank2OK i) ((bank2Order i).symm j) = none) :
    box (axis (2:Fin 16)) (middleRows2 x s j) (z (Paired187.Ordinary.mark2 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  generalize hk : (bank2Order i).symm j = k at hn
  rcases k with (k|k)|(k|k)
  · simp [bankRawLabel] at hn
  · exact middleRows2_bank_combo_origin x z hx s i hi j k hk
  · simp [bankRawLabel] at hn
  · simp [bankRawLabel] at hn

#print axioms middleRows2_bank_combo_of_none_origin
#print axioms ordinary_combo_bank2_origin
end
end RectangularH3.SmallWide.Paired186.Ordinary
