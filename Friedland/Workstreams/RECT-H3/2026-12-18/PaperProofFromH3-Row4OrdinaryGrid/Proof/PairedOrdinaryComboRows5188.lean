import PairedComboPhysical188
import PairedBankRaw187
import PairedOrdinaryMiddle5188
import PairedOrdinaryThird5187

namespace RectangularH3.SmallWide.Paired186.Ordinary
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split172 RectangularH3.SmallWide.Split186
noncomputable section

private def combo5TailIndex (i : Fin 15) : ℕ :=
  (#[0,1,2,3,4,5,13,8,9,11,12,13,14,6,7] : Array ℕ)[i.val]!

private def combo5Band (i : Fin 15) : TailBand 71 mass next coreWidth tailWidth :=
  ⟨bank5Donor i,mass (bank5Donor i) - (71-mass (next (bank5Donor i))),
    by fin_cases i <;> decide,by fin_cases i <;> decide,by fin_cases i <;> decide⟩

private theorem combo5_aligned (i : Fin 15) :
    TailAligned (combo5Band i) (bank5E i) := by
  fin_cases i <;> intro j _hj <;> rfl

private theorem combo5_tail_bound (i : Fin 15) :
    combo5TailIndex i < tailWidth (bank5Donor i) := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 3500000 in
private theorem combo5_survival (i : Fin 15) (j : Fin (bank5 i).survivors.length) :
    combo5TailIndex i ≤ (survivorsEmb (bank5OK i) j).val := by
  fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxHeartbeats 3500000 in
private theorem combo5_exact_mark (i : Fin 15) (j : Fin (bank5 i).survivors.length) :
    (Paired187.Ordinary.mark5 (bankSlots5 i) (bank5Order i (.inl (.inr j)))).val =
      start (bank5Donor i)+coreWidth (bank5Donor i)+combo5TailIndex i := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem combo5_receives (i : Fin 15) :
    ink (bank5Donor i) (tailEval (combo5Band i) ⟨combo5TailIndex i,combo5_tail_bound i⟩)=5 := by
  fin_cases i <;> decide +kernel

/-- Actual mixed-seat survivor in exact forward archive column order. -/
theorem ordinary_combo_bank5_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 5) x)
    (i : Fin 15) (j : Fin (bank5 i).survivors.length) :
    box (axis (5:Fin 16))
      (fun k => eval x (nestedRow (frozenLabels (bank5OK i))
         (bank5S i) (bank5E i) (unitsEmb (bank5OK i)) (survivorsEmb (bank5OK i)) (bank5 i).cutoff
         (.inl (.inr j)) k))
      (z (Paired187.Ordinary.mark5 (bankSlots5 i) (bank5Order i (.inl (.inr j))))) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  rw [bank5_core]
  exact combo_from_labels188 (midFramesFor188 5) 5 (combo5Band i)
    (by fin_cases i <;> decide)
    (frozenLabels (bank5OK i)) (bank5_donor i) (bank5_successor i)
    (bank5S i) rfl (bank5E i) (combo5_aligned i)
    (unitsEmb (bank5OK i)) (survivorsEmb (bank5OK i)) x z hx _ j
    ⟨combo5TailIndex i,combo5_tail_bound i⟩ (combo5_survival i j)
    (combo5_exact_mark i j) (combo5_receives i)

/-- Read the same survivor from the rank matrix's inverse receipt permutation. -/
theorem middleRows5_bank_combo_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 5) x)
    (s : Fin 45) (i : Fin 15) (hi : decodeMiddle5 s = .inr i) (j : Fin 28)
    (k : Fin (bank5 i).survivors.length)
    (hk : (bank5Order i).symm j = .inl (.inr k)) :
    box (axis (5:Fin 16)) (middleRows5 x s j) (z (Paired187.Ordinary.mark5 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  have hs := middle5_slot_readback s
  rw [hi] at hs
  change bankSlots5 i = s at hs
  have h := ordinary_combo_bank5_origin x z hx i k
  have hj : bank5Order i (.inl (.inr k)) = j := by
    rw [← hk,(bank5Order i).apply_symm_apply]
  rw [hs,hj] at h
  rw [middleRows5,hi,Sum.elim_inr,hk]
  exact h

#print axioms middleRows5_bank_combo_origin
theorem middleRows5_bank_combo_of_none_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 5) x)
    (s : Fin 45) (i : Fin 15) (hi : decodeMiddle5 s = .inr i) (j : Fin 28)
    (hn : bankRawLabel (bank5OK i) ((bank5Order i).symm j) = none) :
    box (axis (5:Fin 16)) (middleRows5 x s j) (z (Paired187.Ordinary.mark5 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  generalize hk : (bank5Order i).symm j = k at hn
  rcases k with (k|k)|(k|k)
  · simp [bankRawLabel] at hn
  · exact middleRows5_bank_combo_origin x z hx s i hi j k hk
  · simp [bankRawLabel] at hn
  · simp [bankRawLabel] at hn

#print axioms middleRows5_bank_combo_of_none_origin
#print axioms ordinary_combo_bank5_origin
end
end RectangularH3.SmallWide.Paired186.Ordinary
