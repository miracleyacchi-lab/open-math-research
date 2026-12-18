import PairedComboPhysical188
import PairedBankRaw187
import PairedOrdinaryMiddle10188
import PairedOrdinaryThird10187

namespace RectangularH3.SmallWide.Paired186.Ordinary
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split172 RectangularH3.SmallWide.Split186
noncomputable section

private def combo10TailIndex (i : Fin 15) : ℕ :=
  (#[0,1,2,3,4,5,6,7,14,10,11,12,14,8,9] : Array ℕ)[i.val]!

private def combo10Band (i : Fin 15) : TailBand 71 mass next coreWidth tailWidth :=
  ⟨bank10Donor i,mass (bank10Donor i) - (71-mass (next (bank10Donor i))),
    by fin_cases i <;> decide,by fin_cases i <;> decide,by fin_cases i <;> decide⟩

private theorem combo10_aligned (i : Fin 15) :
    TailAligned (combo10Band i) (bank10E i) := by
  fin_cases i <;> intro j _hj <;> rfl

private theorem combo10_tail_bound (i : Fin 15) :
    combo10TailIndex i < tailWidth (bank10Donor i) := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 3500000 in
private theorem combo10_survival (i : Fin 15) (j : Fin (bank10 i).survivors.length) :
    combo10TailIndex i ≤ (survivorsEmb (bank10OK i) j).val := by
  fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxHeartbeats 3500000 in
private theorem combo10_exact_mark (i : Fin 15) (j : Fin (bank10 i).survivors.length) :
    (Paired187.Ordinary.mark10 (bankSlots10 i) (bank10Order i (.inl (.inr j)))).val =
      start (bank10Donor i)+coreWidth (bank10Donor i)+combo10TailIndex i := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem combo10_receives (i : Fin 15) :
    ink (bank10Donor i) (tailEval (combo10Band i) ⟨combo10TailIndex i,combo10_tail_bound i⟩)=10 := by
  fin_cases i <;> decide +kernel

/-- Actual mixed-seat survivor in exact forward archive column order. -/
theorem ordinary_combo_bank10_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 10) x)
    (i : Fin 15) (j : Fin (bank10 i).survivors.length) :
    box (axis (10:Fin 16))
      (fun k => eval x (nestedRow (frozenLabels (bank10OK i))
         (bank10S i) (bank10E i) (unitsEmb (bank10OK i)) (survivorsEmb (bank10OK i)) (bank10 i).cutoff
         (.inl (.inr j)) k))
      (z (Paired187.Ordinary.mark10 (bankSlots10 i) (bank10Order i (.inl (.inr j))))) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  rw [bank10_core]
  exact combo_from_labels188 (midFramesFor188 10) 10 (combo10Band i)
    (by fin_cases i <;> decide)
    (frozenLabels (bank10OK i)) (bank10_donor i) (bank10_successor i)
    (bank10S i) rfl (bank10E i) (combo10_aligned i)
    (unitsEmb (bank10OK i)) (survivorsEmb (bank10OK i)) x z hx _ j
    ⟨combo10TailIndex i,combo10_tail_bound i⟩ (combo10_survival i j)
    (combo10_exact_mark i j) (combo10_receives i)

/-- Read the same survivor from the rank matrix's inverse receipt permutation. -/
theorem middleRows10_bank_combo_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 10) x)
    (s : Fin 45) (i : Fin 15) (hi : decodeMiddle10 s = .inr i) (j : Fin 28)
    (k : Fin (bank10 i).survivors.length)
    (hk : (bank10Order i).symm j = .inl (.inr k)) :
    box (axis (10:Fin 16)) (middleRows10 x s j) (z (Paired187.Ordinary.mark10 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  have hs := middle10_slot_readback s
  rw [hi] at hs
  change bankSlots10 i = s at hs
  have h := ordinary_combo_bank10_origin x z hx i k
  have hj : bank10Order i (.inl (.inr k)) = j := by
    rw [← hk,(bank10Order i).apply_symm_apply]
  rw [hs,hj] at h
  rw [middleRows10,hi,Sum.elim_inr,hk]
  exact h

#print axioms middleRows10_bank_combo_origin
theorem middleRows10_bank_combo_of_none_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 10) x)
    (s : Fin 45) (i : Fin 15) (hi : decodeMiddle10 s = .inr i) (j : Fin 28)
    (hn : bankRawLabel (bank10OK i) ((bank10Order i).symm j) = none) :
    box (axis (10:Fin 16)) (middleRows10 x s j) (z (Paired187.Ordinary.mark10 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  generalize hk : (bank10Order i).symm j = k at hn
  rcases k with (k|k)|(k|k)
  · simp [bankRawLabel] at hn
  · exact middleRows10_bank_combo_origin x z hx s i hi j k hk
  · simp [bankRawLabel] at hn
  · simp [bankRawLabel] at hn

#print axioms middleRows10_bank_combo_of_none_origin
#print axioms ordinary_combo_bank10_origin
end
end RectangularH3.SmallWide.Paired186.Ordinary
