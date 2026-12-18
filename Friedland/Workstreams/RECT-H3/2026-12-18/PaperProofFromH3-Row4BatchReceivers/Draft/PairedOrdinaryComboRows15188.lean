import PairedComboPhysical188
import PairedBankRaw187
import PairedOrdinaryMiddle15188
import PairedOrdinaryThird15187

namespace RectangularH3.SmallWide.Paired186.Ordinary
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split172 RectangularH3.SmallWide.Split186
noncomputable section

private def combo15TailIndex (i : Fin 10) : ℕ :=
  (#[0,1,2,3,4,5,6,7,9,14] : Array ℕ)[i.val]!

private def combo15Band (i : Fin 10) : TailBand 71 mass next coreWidth tailWidth :=
  ⟨bank15Donor i,mass (bank15Donor i) - (71-mass (next (bank15Donor i))),
    by fin_cases i <;> decide,by fin_cases i <;> decide,by fin_cases i <;> decide⟩

private theorem combo15_aligned (i : Fin 10) :
    TailAligned (combo15Band i) (bank15E i) := by
  fin_cases i <;> intro j _hj <;> rfl

private theorem combo15_tail_bound (i : Fin 10) :
    combo15TailIndex i < tailWidth (bank15Donor i) := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 3500000 in
private theorem combo15_survival (i : Fin 10) (j : Fin (bank15 i).survivors.length) :
    combo15TailIndex i ≤ (survivorsEmb (bank15OK i) j).val := by
  fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxHeartbeats 3500000 in
private theorem combo15_exact_mark (i : Fin 10) (j : Fin (bank15 i).survivors.length) :
    (Paired187.Ordinary.mark15 (bankSlots15 i) (bank15Order i (.inl (.inr j)))).val =
      start (bank15Donor i)+coreWidth (bank15Donor i)+combo15TailIndex i := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem combo15_receives (i : Fin 10) :
    ink (bank15Donor i) (tailEval (combo15Band i) ⟨combo15TailIndex i,combo15_tail_bound i⟩)=15 := by
  fin_cases i <;> decide +kernel

/-- Actual mixed-seat survivor in exact forward archive column order. -/
theorem ordinary_combo_bank15_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 15) x)
    (i : Fin 10) (j : Fin (bank15 i).survivors.length) :
    box (axis (15:Fin 16))
      (fun k => eval x (nestedRow (frozenLabels (bank15OK i))
         (bank15S i) (bank15E i) (unitsEmb (bank15OK i)) (survivorsEmb (bank15OK i)) (bank15 i).cutoff
         (.inl (.inr j)) k))
      (z (Paired187.Ordinary.mark15 (bankSlots15 i) (bank15Order i (.inl (.inr j))))) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  rw [bank15_core]
  exact combo_from_labels188 (midFramesFor188 15) 15 (combo15Band i)
    (by fin_cases i <;> decide)
    (frozenLabels (bank15OK i)) (bank15_donor i) (bank15_successor i)
    (bank15S i) rfl (bank15E i) (combo15_aligned i)
    (unitsEmb (bank15OK i)) (survivorsEmb (bank15OK i)) x z hx _ j
    ⟨combo15TailIndex i,combo15_tail_bound i⟩ (combo15_survival i j)
    (combo15_exact_mark i j) (combo15_receives i)

/-- Read the same survivor from the rank matrix's inverse receipt permutation. -/
theorem middleRows15_bank_combo_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 15) x)
    (s : Fin 44) (i : Fin 10) (hi : decodeMiddle15 s = .inr i) (j : Fin 27)
    (k : Fin (bank15 i).survivors.length)
    (hk : (bank15Order i).symm j = .inl (.inr k)) :
    box (axis (15:Fin 16)) (middleRows15 x s j) (z (Paired187.Ordinary.mark15 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  have hs := middle15_slot_readback s
  rw [hi] at hs
  change bankSlots15 i = s at hs
  have h := ordinary_combo_bank15_origin x z hx i k
  have hj : bank15Order i (.inl (.inr k)) = j := by
    rw [← hk,(bank15Order i).apply_symm_apply]
  rw [hs,hj] at h
  rw [middleRows15,hi,Sum.elim_inr,hk]
  exact h

#print axioms middleRows15_bank_combo_origin
theorem middleRows15_bank_combo_of_none_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 15) x)
    (s : Fin 44) (i : Fin 10) (hi : decodeMiddle15 s = .inr i) (j : Fin 27)
    (hn : bankRawLabel (bank15OK i) ((bank15Order i).symm j) = none) :
    box (axis (15:Fin 16)) (middleRows15 x s j) (z (Paired187.Ordinary.mark15 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  generalize hk : (bank15Order i).symm j = k at hn
  rcases k with (k|k)|(k|k)
  · simp [bankRawLabel] at hn
  · exact middleRows15_bank_combo_origin x z hx s i hi j k hk
  · simp [bankRawLabel] at hn
  · simp [bankRawLabel] at hn

#print axioms middleRows15_bank_combo_of_none_origin
#print axioms ordinary_combo_bank15_origin
end
end RectangularH3.SmallWide.Paired186.Ordinary
