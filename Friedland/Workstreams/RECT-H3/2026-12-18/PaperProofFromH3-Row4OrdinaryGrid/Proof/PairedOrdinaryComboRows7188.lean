import PairedComboPhysical188
import PairedBankRaw187
import PairedOrdinaryMiddle7188
import PairedOrdinaryThird7187

namespace RectangularH3.SmallWide.Paired186.Ordinary
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split172 RectangularH3.SmallWide.Split186
noncomputable section

private def combo7TailIndex (i : Fin 17) : ℕ :=
  (#[0,1,2,3,4,5,6,10,14,12,13,14,9,10,11,6,8] : Array ℕ)[i.val]!

private def combo7Band (i : Fin 17) : TailBand 71 mass next coreWidth tailWidth :=
  ⟨bank7Donor i,mass (bank7Donor i) - (71-mass (next (bank7Donor i))),
    by fin_cases i <;> decide,by fin_cases i <;> decide,by fin_cases i <;> decide⟩

private theorem combo7_aligned (i : Fin 17) :
    TailAligned (combo7Band i) (bank7E i) := by
  fin_cases i <;> intro j _hj <;> rfl

private theorem combo7_tail_bound (i : Fin 17) :
    combo7TailIndex i < tailWidth (bank7Donor i) := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 3500000 in
private theorem combo7_survival (i : Fin 17) (j : Fin (bank7 i).survivors.length) :
    combo7TailIndex i ≤ (survivorsEmb (bank7OK i) j).val := by
  fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxHeartbeats 3500000 in
private theorem combo7_exact_mark (i : Fin 17) (j : Fin (bank7 i).survivors.length) :
    (Paired187.Ordinary.mark7 (bankSlots7 i) (bank7Order i (.inl (.inr j)))).val =
      start (bank7Donor i)+coreWidth (bank7Donor i)+combo7TailIndex i := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem combo7_receives (i : Fin 17) :
    ink (bank7Donor i) (tailEval (combo7Band i) ⟨combo7TailIndex i,combo7_tail_bound i⟩)=7 := by
  fin_cases i <;> decide +kernel

/-- Actual mixed-seat survivor in exact forward archive column order. -/
theorem ordinary_combo_bank7_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 7) x)
    (i : Fin 17) (j : Fin (bank7 i).survivors.length) :
    box (axis (7:Fin 16))
      (fun k => eval x (nestedRow (frozenLabels (bank7OK i))
         (bank7S i) (bank7E i) (unitsEmb (bank7OK i)) (survivorsEmb (bank7OK i)) (bank7 i).cutoff
         (.inl (.inr j)) k))
      (z (Paired187.Ordinary.mark7 (bankSlots7 i) (bank7Order i (.inl (.inr j))))) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  rw [bank7_core]
  exact combo_from_labels188 (midFramesFor188 7) 7 (combo7Band i)
    (by fin_cases i <;> decide)
    (frozenLabels (bank7OK i)) (bank7_donor i) (bank7_successor i)
    (bank7S i) rfl (bank7E i) (combo7_aligned i)
    (unitsEmb (bank7OK i)) (survivorsEmb (bank7OK i)) x z hx _ j
    ⟨combo7TailIndex i,combo7_tail_bound i⟩ (combo7_survival i j)
    (combo7_exact_mark i j) (combo7_receives i)

/-- Read the same survivor from the rank matrix's inverse receipt permutation. -/
theorem middleRows7_bank_combo_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 7) x)
    (s : Fin 45) (i : Fin 17) (hi : decodeMiddle7 s = .inr i) (j : Fin 28)
    (k : Fin (bank7 i).survivors.length)
    (hk : (bank7Order i).symm j = .inl (.inr k)) :
    box (axis (7:Fin 16)) (middleRows7 x s j) (z (Paired187.Ordinary.mark7 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  have hs := middle7_slot_readback s
  rw [hi] at hs
  change bankSlots7 i = s at hs
  have h := ordinary_combo_bank7_origin x z hx i k
  have hj : bank7Order i (.inl (.inr k)) = j := by
    rw [← hk,(bank7Order i).apply_symm_apply]
  rw [hs,hj] at h
  rw [middleRows7,hi,Sum.elim_inr,hk]
  exact h

#print axioms middleRows7_bank_combo_origin
theorem middleRows7_bank_combo_of_none_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 7) x)
    (s : Fin 45) (i : Fin 17) (hi : decodeMiddle7 s = .inr i) (j : Fin 28)
    (hn : bankRawLabel (bank7OK i) ((bank7Order i).symm j) = none) :
    box (axis (7:Fin 16)) (middleRows7 x s j) (z (Paired187.Ordinary.mark7 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  generalize hk : (bank7Order i).symm j = k at hn
  rcases k with (k|k)|(k|k)
  · simp [bankRawLabel] at hn
  · exact middleRows7_bank_combo_origin x z hx s i hi j k hk
  · simp [bankRawLabel] at hn
  · simp [bankRawLabel] at hn

#print axioms middleRows7_bank_combo_of_none_origin
#print axioms ordinary_combo_bank7_origin
end
end RectangularH3.SmallWide.Paired186.Ordinary
