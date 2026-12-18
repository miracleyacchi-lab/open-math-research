import PairedComboPhysical188
import PairedBankRaw187
import PairedOrdinaryMiddle3188
import PairedOrdinaryThird3187

namespace RectangularH3.SmallWide.Paired186.Ordinary
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split172 RectangularH3.SmallWide.Split186
noncomputable section

private def combo3TailIndex (i : Fin 13) : ℕ :=
  (#[0,1,2,3,4,7,8,9,10,11,12,5,6] : Array ℕ)[i.val]!

private def combo3Band (i : Fin 13) : TailBand 71 mass next coreWidth tailWidth :=
  ⟨bank3Donor i,mass (bank3Donor i) - (71-mass (next (bank3Donor i))),
    by fin_cases i <;> decide,by fin_cases i <;> decide,by fin_cases i <;> decide⟩

private theorem combo3_aligned (i : Fin 13) :
    TailAligned (combo3Band i) (bank3E i) := by
  fin_cases i <;> intro j _hj <;> rfl

private theorem combo3_tail_bound (i : Fin 13) :
    combo3TailIndex i < tailWidth (bank3Donor i) := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 3500000 in
private theorem combo3_survival (i : Fin 13) (j : Fin (bank3 i).survivors.length) :
    combo3TailIndex i ≤ (survivorsEmb (bank3OK i) j).val := by
  fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxHeartbeats 3500000 in
private theorem combo3_exact_mark (i : Fin 13) (j : Fin (bank3 i).survivors.length) :
    (Paired187.Ordinary.mark3 (bankSlots3 i) (bank3Order i (.inl (.inr j)))).val =
      start (bank3Donor i)+coreWidth (bank3Donor i)+combo3TailIndex i := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem combo3_receives (i : Fin 13) :
    ink (bank3Donor i) (tailEval (combo3Band i) ⟨combo3TailIndex i,combo3_tail_bound i⟩)=3 := by
  fin_cases i <;> decide +kernel

/-- Actual mixed-seat survivor in exact forward archive column order. -/
theorem ordinary_combo_bank3_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 3) x)
    (i : Fin 13) (j : Fin (bank3 i).survivors.length) :
    box (axis (3:Fin 16))
      (fun k => eval x (nestedRow (frozenLabels (bank3OK i))
         (bank3S i) (bank3E i) (unitsEmb (bank3OK i)) (survivorsEmb (bank3OK i)) (bank3 i).cutoff
         (.inl (.inr j)) k))
      (z (Paired187.Ordinary.mark3 (bankSlots3 i) (bank3Order i (.inl (.inr j))))) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  rw [bank3_core]
  exact combo_from_labels188 (midFramesFor188 3) 3 (combo3Band i)
    (by fin_cases i <;> decide)
    (frozenLabels (bank3OK i)) (bank3_donor i) (bank3_successor i)
    (bank3S i) rfl (bank3E i) (combo3_aligned i)
    (unitsEmb (bank3OK i)) (survivorsEmb (bank3OK i)) x z hx _ j
    ⟨combo3TailIndex i,combo3_tail_bound i⟩ (combo3_survival i j)
    (combo3_exact_mark i j) (combo3_receives i)

/-- Read the same survivor from the rank matrix's inverse receipt permutation. -/
theorem middleRows3_bank_combo_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 3) x)
    (s : Fin 45) (i : Fin 13) (hi : decodeMiddle3 s = .inr i) (j : Fin 28)
    (k : Fin (bank3 i).survivors.length)
    (hk : (bank3Order i).symm j = .inl (.inr k)) :
    box (axis (3:Fin 16)) (middleRows3 x s j) (z (Paired187.Ordinary.mark3 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  have hs := middle3_slot_readback s
  rw [hi] at hs
  change bankSlots3 i = s at hs
  have h := ordinary_combo_bank3_origin x z hx i k
  have hj : bank3Order i (.inl (.inr k)) = j := by
    rw [← hk,(bank3Order i).apply_symm_apply]
  rw [hs,hj] at h
  rw [middleRows3,hi,Sum.elim_inr,hk]
  exact h

#print axioms middleRows3_bank_combo_origin
theorem middleRows3_bank_combo_of_none_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 3) x)
    (s : Fin 45) (i : Fin 13) (hi : decodeMiddle3 s = .inr i) (j : Fin 28)
    (hn : bankRawLabel (bank3OK i) ((bank3Order i).symm j) = none) :
    box (axis (3:Fin 16)) (middleRows3 x s j) (z (Paired187.Ordinary.mark3 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  generalize hk : (bank3Order i).symm j = k at hn
  rcases k with (k|k)|(k|k)
  · simp [bankRawLabel] at hn
  · exact middleRows3_bank_combo_origin x z hx s i hi j k hk
  · simp [bankRawLabel] at hn
  · simp [bankRawLabel] at hn

#print axioms middleRows3_bank_combo_of_none_origin
#print axioms ordinary_combo_bank3_origin
end
end RectangularH3.SmallWide.Paired186.Ordinary
