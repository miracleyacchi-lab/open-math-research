import PairedComboPhysical188
import PairedBankRaw187
import PairedOrdinaryMiddle11188
import PairedOrdinaryThird11187

namespace RectangularH3.SmallWide.Paired186.Ordinary
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split172 RectangularH3.SmallWide.Split186
noncomputable section

private def combo11TailIndex (i : Fin 15) : ℕ :=
  (#[0,1,2,3,4,5,6,7,8,10,11,12,13,8,9] : Array ℕ)[i.val]!

private def combo11Band (i : Fin 15) : TailBand 71 mass next coreWidth tailWidth :=
  ⟨bank11Donor i,mass (bank11Donor i) - (71-mass (next (bank11Donor i))),
    by fin_cases i <;> decide,by fin_cases i <;> decide,by fin_cases i <;> decide⟩

private theorem combo11_aligned (i : Fin 15) :
    TailAligned (combo11Band i) (bank11E i) := by
  fin_cases i <;> intro j _hj <;> rfl

private theorem combo11_tail_bound (i : Fin 15) :
    combo11TailIndex i < tailWidth (bank11Donor i) := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 3500000 in
private theorem combo11_survival (i : Fin 15) (j : Fin (bank11 i).survivors.length) :
    combo11TailIndex i ≤ (survivorsEmb (bank11OK i) j).val := by
  fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxHeartbeats 3500000 in
private theorem combo11_exact_mark (i : Fin 15) (j : Fin (bank11 i).survivors.length) :
    (Paired187.Ordinary.mark11 (bankSlots11 i) (bank11Order i (.inl (.inr j)))).val =
      start (bank11Donor i)+coreWidth (bank11Donor i)+combo11TailIndex i := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem combo11_receives (i : Fin 15) :
    ink (bank11Donor i) (tailEval (combo11Band i) ⟨combo11TailIndex i,combo11_tail_bound i⟩)=11 := by
  fin_cases i <;> decide +kernel

/-- Actual mixed-seat survivor in exact forward archive column order. -/
theorem ordinary_combo_bank11_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 11) x)
    (i : Fin 15) (j : Fin (bank11 i).survivors.length) :
    box (axis (11:Fin 16))
      (fun k => eval x (nestedRow (frozenLabels (bank11OK i))
         (bank11S i) (bank11E i) (unitsEmb (bank11OK i)) (survivorsEmb (bank11OK i)) (bank11 i).cutoff
         (.inl (.inr j)) k))
      (z (Paired187.Ordinary.mark11 (bankSlots11 i) (bank11Order i (.inl (.inr j))))) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  rw [bank11_core]
  exact combo_from_labels188 (midFramesFor188 11) 11 (combo11Band i)
    (by fin_cases i <;> decide)
    (frozenLabels (bank11OK i)) (bank11_donor i) (bank11_successor i)
    (bank11S i) rfl (bank11E i) (combo11_aligned i)
    (unitsEmb (bank11OK i)) (survivorsEmb (bank11OK i)) x z hx _ j
    ⟨combo11TailIndex i,combo11_tail_bound i⟩ (combo11_survival i j)
    (combo11_exact_mark i j) (combo11_receives i)

/-- Read the same survivor from the rank matrix's inverse receipt permutation. -/
theorem middleRows11_bank_combo_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 11) x)
    (s : Fin 45) (i : Fin 15) (hi : decodeMiddle11 s = .inr i) (j : Fin 28)
    (k : Fin (bank11 i).survivors.length)
    (hk : (bank11Order i).symm j = .inl (.inr k)) :
    box (axis (11:Fin 16)) (middleRows11 x s j) (z (Paired187.Ordinary.mark11 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  have hs := middle11_slot_readback s
  rw [hi] at hs
  change bankSlots11 i = s at hs
  have h := ordinary_combo_bank11_origin x z hx i k
  have hj : bank11Order i (.inl (.inr k)) = j := by
    rw [← hk,(bank11Order i).apply_symm_apply]
  rw [hs,hj] at h
  rw [middleRows11,hi,Sum.elim_inr,hk]
  exact h

#print axioms middleRows11_bank_combo_origin
theorem middleRows11_bank_combo_of_none_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 11) x)
    (s : Fin 45) (i : Fin 15) (hi : decodeMiddle11 s = .inr i) (j : Fin 28)
    (hn : bankRawLabel (bank11OK i) ((bank11Order i).symm j) = none) :
    box (axis (11:Fin 16)) (middleRows11 x s j) (z (Paired187.Ordinary.mark11 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  generalize hk : (bank11Order i).symm j = k at hn
  rcases k with (k|k)|(k|k)
  · simp [bankRawLabel] at hn
  · exact middleRows11_bank_combo_origin x z hx s i hi j k hk
  · simp [bankRawLabel] at hn
  · simp [bankRawLabel] at hn

#print axioms middleRows11_bank_combo_of_none_origin
#print axioms ordinary_combo_bank11_origin
end
end RectangularH3.SmallWide.Paired186.Ordinary
