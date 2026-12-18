import PairedComboPhysical188
import PairedBankRaw187
import PairedOrdinaryMiddle12188
import PairedOrdinaryThird12187

namespace RectangularH3.SmallWide.Paired186.Ordinary
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split172 RectangularH3.SmallWide.Split186
noncomputable section

private def combo12TailIndex (i : Fin 17) : ℕ :=
  (#[0,1,2,3,4,5,6,7,8,9,14,11,12,13,14,9,10] : Array ℕ)[i.val]!

private def combo12Band (i : Fin 17) : TailBand 71 mass next coreWidth tailWidth :=
  ⟨bank12Donor i,mass (bank12Donor i) - (71-mass (next (bank12Donor i))),
    by fin_cases i <;> decide,by fin_cases i <;> decide,by fin_cases i <;> decide⟩

private theorem combo12_aligned (i : Fin 17) :
    TailAligned (combo12Band i) (bank12E i) := by
  fin_cases i <;> intro j _hj <;> rfl

private theorem combo12_tail_bound (i : Fin 17) :
    combo12TailIndex i < tailWidth (bank12Donor i) := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 3500000 in
private theorem combo12_survival (i : Fin 17) (j : Fin (bank12 i).survivors.length) :
    combo12TailIndex i ≤ (survivorsEmb (bank12OK i) j).val := by
  fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxHeartbeats 3500000 in
private theorem combo12_exact_mark (i : Fin 17) (j : Fin (bank12 i).survivors.length) :
    (Paired187.Ordinary.mark12 (bankSlots12 i) (bank12Order i (.inl (.inr j)))).val =
      start (bank12Donor i)+coreWidth (bank12Donor i)+combo12TailIndex i := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem combo12_receives (i : Fin 17) :
    ink (bank12Donor i) (tailEval (combo12Band i) ⟨combo12TailIndex i,combo12_tail_bound i⟩)=12 := by
  fin_cases i <;> decide +kernel

/-- Actual mixed-seat survivor in exact forward archive column order. -/
theorem ordinary_combo_bank12_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 12) x)
    (i : Fin 17) (j : Fin (bank12 i).survivors.length) :
    box (axis (12:Fin 16))
      (fun k => eval x (nestedRow (frozenLabels (bank12OK i))
         (bank12S i) (bank12E i) (unitsEmb (bank12OK i)) (survivorsEmb (bank12OK i)) (bank12 i).cutoff
         (.inl (.inr j)) k))
      (z (Paired187.Ordinary.mark12 (bankSlots12 i) (bank12Order i (.inl (.inr j))))) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  rw [bank12_core]
  exact combo_from_labels188 (midFramesFor188 12) 12 (combo12Band i)
    (by fin_cases i <;> decide)
    (frozenLabels (bank12OK i)) (bank12_donor i) (bank12_successor i)
    (bank12S i) rfl (bank12E i) (combo12_aligned i)
    (unitsEmb (bank12OK i)) (survivorsEmb (bank12OK i)) x z hx _ j
    ⟨combo12TailIndex i,combo12_tail_bound i⟩ (combo12_survival i j)
    (combo12_exact_mark i j) (combo12_receives i)

/-- Read the same survivor from the rank matrix's inverse receipt permutation. -/
theorem middleRows12_bank_combo_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 12) x)
    (s : Fin 45) (i : Fin 17) (hi : decodeMiddle12 s = .inr i) (j : Fin 28)
    (k : Fin (bank12 i).survivors.length)
    (hk : (bank12Order i).symm j = .inl (.inr k)) :
    box (axis (12:Fin 16)) (middleRows12 x s j) (z (Paired187.Ordinary.mark12 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  have hs := middle12_slot_readback s
  rw [hi] at hs
  change bankSlots12 i = s at hs
  have h := ordinary_combo_bank12_origin x z hx i k
  have hj : bank12Order i (.inl (.inr k)) = j := by
    rw [← hk,(bank12Order i).apply_symm_apply]
  rw [hs,hj] at h
  rw [middleRows12,hi,Sum.elim_inr,hk]
  exact h

#print axioms middleRows12_bank_combo_origin
theorem middleRows12_bank_combo_of_none_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 12) x)
    (s : Fin 45) (i : Fin 17) (hi : decodeMiddle12 s = .inr i) (j : Fin 28)
    (hn : bankRawLabel (bank12OK i) ((bank12Order i).symm j) = none) :
    box (axis (12:Fin 16)) (middleRows12 x s j) (z (Paired187.Ordinary.mark12 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  generalize hk : (bank12Order i).symm j = k at hn
  rcases k with (k|k)|(k|k)
  · simp [bankRawLabel] at hn
  · exact middleRows12_bank_combo_origin x z hx s i hi j k hk
  · simp [bankRawLabel] at hn
  · simp [bankRawLabel] at hn

#print axioms middleRows12_bank_combo_of_none_origin
#print axioms ordinary_combo_bank12_origin
end
end RectangularH3.SmallWide.Paired186.Ordinary
