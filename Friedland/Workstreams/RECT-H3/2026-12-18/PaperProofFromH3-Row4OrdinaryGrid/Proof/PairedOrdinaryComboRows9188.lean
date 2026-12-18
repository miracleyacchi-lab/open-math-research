import PairedComboPhysical188
import PairedBankRaw187
import PairedOrdinaryMiddle9188
import PairedOrdinaryThird9187

namespace RectangularH3.SmallWide.Paired186.Ordinary
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split172 RectangularH3.SmallWide.Split186
noncomputable section

private def combo9TailIndex (i : Fin 15) : ℕ :=
  (#[0,1,2,3,4,5,6,7,13,9,10,11,13,7,8] : Array ℕ)[i.val]!

private def combo9Band (i : Fin 15) : TailBand 71 mass next coreWidth tailWidth :=
  ⟨bank9Donor i,mass (bank9Donor i) - (71-mass (next (bank9Donor i))),
    by fin_cases i <;> decide,by fin_cases i <;> decide,by fin_cases i <;> decide⟩

private theorem combo9_aligned (i : Fin 15) :
    TailAligned (combo9Band i) (bank9E i) := by
  fin_cases i <;> intro j _hj <;> rfl

private theorem combo9_tail_bound (i : Fin 15) :
    combo9TailIndex i < tailWidth (bank9Donor i) := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 3500000 in
private theorem combo9_survival (i : Fin 15) (j : Fin (bank9 i).survivors.length) :
    combo9TailIndex i ≤ (survivorsEmb (bank9OK i) j).val := by
  fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxHeartbeats 3500000 in
private theorem combo9_exact_mark (i : Fin 15) (j : Fin (bank9 i).survivors.length) :
    (Paired187.Ordinary.mark9 (bankSlots9 i) (bank9Order i (.inl (.inr j)))).val =
      start (bank9Donor i)+coreWidth (bank9Donor i)+combo9TailIndex i := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem combo9_receives (i : Fin 15) :
    ink (bank9Donor i) (tailEval (combo9Band i) ⟨combo9TailIndex i,combo9_tail_bound i⟩)=9 := by
  fin_cases i <;> decide +kernel

/-- Actual mixed-seat survivor in exact forward archive column order. -/
theorem ordinary_combo_bank9_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 9) x)
    (i : Fin 15) (j : Fin (bank9 i).survivors.length) :
    box (axis (9:Fin 16))
      (fun k => eval x (nestedRow (frozenLabels (bank9OK i))
         (bank9S i) (bank9E i) (unitsEmb (bank9OK i)) (survivorsEmb (bank9OK i)) (bank9 i).cutoff
         (.inl (.inr j)) k))
      (z (Paired187.Ordinary.mark9 (bankSlots9 i) (bank9Order i (.inl (.inr j))))) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  rw [bank9_core]
  exact combo_from_labels188 (midFramesFor188 9) 9 (combo9Band i)
    (by fin_cases i <;> decide)
    (frozenLabels (bank9OK i)) (bank9_donor i) (bank9_successor i)
    (bank9S i) rfl (bank9E i) (combo9_aligned i)
    (unitsEmb (bank9OK i)) (survivorsEmb (bank9OK i)) x z hx _ j
    ⟨combo9TailIndex i,combo9_tail_bound i⟩ (combo9_survival i j)
    (combo9_exact_mark i j) (combo9_receives i)

/-- Read the same survivor from the rank matrix's inverse receipt permutation. -/
theorem middleRows9_bank_combo_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 9) x)
    (s : Fin 45) (i : Fin 15) (hi : decodeMiddle9 s = .inr i) (j : Fin 28)
    (k : Fin (bank9 i).survivors.length)
    (hk : (bank9Order i).symm j = .inl (.inr k)) :
    box (axis (9:Fin 16)) (middleRows9 x s j) (z (Paired187.Ordinary.mark9 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  have hs := middle9_slot_readback s
  rw [hi] at hs
  change bankSlots9 i = s at hs
  have h := ordinary_combo_bank9_origin x z hx i k
  have hj : bank9Order i (.inl (.inr k)) = j := by
    rw [← hk,(bank9Order i).apply_symm_apply]
  rw [hs,hj] at h
  rw [middleRows9,hi,Sum.elim_inr,hk]
  exact h

#print axioms middleRows9_bank_combo_origin
theorem middleRows9_bank_combo_of_none_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 9) x)
    (s : Fin 45) (i : Fin 15) (hi : decodeMiddle9 s = .inr i) (j : Fin 28)
    (hn : bankRawLabel (bank9OK i) ((bank9Order i).symm j) = none) :
    box (axis (9:Fin 16)) (middleRows9 x s j) (z (Paired187.Ordinary.mark9 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  generalize hk : (bank9Order i).symm j = k at hn
  rcases k with (k|k)|(k|k)
  · simp [bankRawLabel] at hn
  · exact middleRows9_bank_combo_origin x z hx s i hi j k hk
  · simp [bankRawLabel] at hn
  · simp [bankRawLabel] at hn

#print axioms middleRows9_bank_combo_of_none_origin
#print axioms ordinary_combo_bank9_origin
end
end RectangularH3.SmallWide.Paired186.Ordinary
