import PairedComboPhysical188
import PairedBankRaw187
import PairedOrdinaryMiddle4188
import PairedOrdinaryThird4187

namespace RectangularH3.SmallWide.Paired186.Ordinary
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split172 RectangularH3.SmallWide.Split186
noncomputable section

private def combo4TailIndex (i : Fin 17) : ℕ :=
  (#[0,1,2,3,4,5,10,11,12,13,14,7,8,9,10,5,6] : Array ℕ)[i.val]!

private def combo4Band (i : Fin 17) : TailBand 71 mass next coreWidth tailWidth :=
  ⟨bank4Donor i,mass (bank4Donor i) - (71-mass (next (bank4Donor i))),
    by fin_cases i <;> decide,by fin_cases i <;> decide,by fin_cases i <;> decide⟩

private theorem combo4_aligned (i : Fin 17) :
    TailAligned (combo4Band i) (bank4E i) := by
  fin_cases i <;> intro j _hj <;> rfl

private theorem combo4_tail_bound (i : Fin 17) :
    combo4TailIndex i < tailWidth (bank4Donor i) := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 3500000 in
private theorem combo4_survival (i : Fin 17) (j : Fin (bank4 i).survivors.length) :
    combo4TailIndex i ≤ (survivorsEmb (bank4OK i) j).val := by
  fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxHeartbeats 3500000 in
private theorem combo4_exact_mark (i : Fin 17) (j : Fin (bank4 i).survivors.length) :
    (Paired187.Ordinary.mark4 (bankSlots4 i) (bank4Order i (.inl (.inr j)))).val =
      start (bank4Donor i)+coreWidth (bank4Donor i)+combo4TailIndex i := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem combo4_receives (i : Fin 17) :
    ink (bank4Donor i) (tailEval (combo4Band i) ⟨combo4TailIndex i,combo4_tail_bound i⟩)=4 := by
  fin_cases i <;> decide +kernel

/-- Actual mixed-seat survivor in exact forward archive column order. -/
theorem ordinary_combo_bank4_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 4) x)
    (i : Fin 17) (j : Fin (bank4 i).survivors.length) :
    box (axis (4:Fin 16))
      (fun k => eval x (nestedRow (frozenLabels (bank4OK i))
         (bank4S i) (bank4E i) (unitsEmb (bank4OK i)) (survivorsEmb (bank4OK i)) (bank4 i).cutoff
         (.inl (.inr j)) k))
      (z (Paired187.Ordinary.mark4 (bankSlots4 i) (bank4Order i (.inl (.inr j))))) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  rw [bank4_core]
  exact combo_from_labels188 (midFramesFor188 4) 4 (combo4Band i)
    (by fin_cases i <;> decide)
    (frozenLabels (bank4OK i)) (bank4_donor i) (bank4_successor i)
    (bank4S i) rfl (bank4E i) (combo4_aligned i)
    (unitsEmb (bank4OK i)) (survivorsEmb (bank4OK i)) x z hx _ j
    ⟨combo4TailIndex i,combo4_tail_bound i⟩ (combo4_survival i j)
    (combo4_exact_mark i j) (combo4_receives i)

/-- Read the same survivor from the rank matrix's inverse receipt permutation. -/
theorem middleRows4_bank_combo_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 4) x)
    (s : Fin 45) (i : Fin 17) (hi : decodeMiddle4 s = .inr i) (j : Fin 28)
    (k : Fin (bank4 i).survivors.length)
    (hk : (bank4Order i).symm j = .inl (.inr k)) :
    box (axis (4:Fin 16)) (middleRows4 x s j) (z (Paired187.Ordinary.mark4 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  have hs := middle4_slot_readback s
  rw [hi] at hs
  change bankSlots4 i = s at hs
  have h := ordinary_combo_bank4_origin x z hx i k
  have hj : bank4Order i (.inl (.inr k)) = j := by
    rw [← hk,(bank4Order i).apply_symm_apply]
  rw [hs,hj] at h
  rw [middleRows4,hi,Sum.elim_inr,hk]
  exact h

#print axioms middleRows4_bank_combo_origin
theorem middleRows4_bank_combo_of_none_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 4) x)
    (s : Fin 45) (i : Fin 17) (hi : decodeMiddle4 s = .inr i) (j : Fin 28)
    (hn : bankRawLabel (bank4OK i) ((bank4Order i).symm j) = none) :
    box (axis (4:Fin 16)) (middleRows4 x s j) (z (Paired187.Ordinary.mark4 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  generalize hk : (bank4Order i).symm j = k at hn
  rcases k with (k|k)|(k|k)
  · simp [bankRawLabel] at hn
  · exact middleRows4_bank_combo_origin x z hx s i hi j k hk
  · simp [bankRawLabel] at hn
  · simp [bankRawLabel] at hn

#print axioms middleRows4_bank_combo_of_none_origin
#print axioms ordinary_combo_bank4_origin
end
end RectangularH3.SmallWide.Paired186.Ordinary
