import PairedComboPhysical188
import PairedBankRaw187
import PairedOrdinaryMiddle6188
import PairedOrdinaryThird6187

namespace RectangularH3.SmallWide.Paired186.Ordinary
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split172 RectangularH3.SmallWide.Split186
noncomputable section

private def combo6TailIndex (i : Fin 15) : ℕ :=
  (#[0,1,2,3,4,5,7,9,10,11,12,14,8,6,7] : Array ℕ)[i.val]!

private def combo6Band (i : Fin 15) : TailBand 71 mass next coreWidth tailWidth :=
  ⟨bank6Donor i,mass (bank6Donor i) - (71-mass (next (bank6Donor i))),
    by fin_cases i <;> decide,by fin_cases i <;> decide,by fin_cases i <;> decide⟩

private theorem combo6_aligned (i : Fin 15) :
    TailAligned (combo6Band i) (bank6E i) := by
  fin_cases i <;> intro j _hj <;> rfl

private theorem combo6_tail_bound (i : Fin 15) :
    combo6TailIndex i < tailWidth (bank6Donor i) := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 3500000 in
private theorem combo6_survival (i : Fin 15) (j : Fin (bank6 i).survivors.length) :
    combo6TailIndex i ≤ (survivorsEmb (bank6OK i) j).val := by
  fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxHeartbeats 3500000 in
private theorem combo6_exact_mark (i : Fin 15) (j : Fin (bank6 i).survivors.length) :
    (Paired187.Ordinary.mark6 (bankSlots6 i) (bank6Order i (.inl (.inr j)))).val =
      start (bank6Donor i)+coreWidth (bank6Donor i)+combo6TailIndex i := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem combo6_receives (i : Fin 15) :
    ink (bank6Donor i) (tailEval (combo6Band i) ⟨combo6TailIndex i,combo6_tail_bound i⟩)=6 := by
  fin_cases i <;> decide +kernel

/-- Actual mixed-seat survivor in exact forward archive column order. -/
theorem ordinary_combo_bank6_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 6) x)
    (i : Fin 15) (j : Fin (bank6 i).survivors.length) :
    box (axis (6:Fin 16))
      (fun k => eval x (nestedRow (frozenLabels (bank6OK i))
         (bank6S i) (bank6E i) (unitsEmb (bank6OK i)) (survivorsEmb (bank6OK i)) (bank6 i).cutoff
         (.inl (.inr j)) k))
      (z (Paired187.Ordinary.mark6 (bankSlots6 i) (bank6Order i (.inl (.inr j))))) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  rw [bank6_core]
  exact combo_from_labels188 (midFramesFor188 6) 6 (combo6Band i)
    (by fin_cases i <;> decide)
    (frozenLabels (bank6OK i)) (bank6_donor i) (bank6_successor i)
    (bank6S i) rfl (bank6E i) (combo6_aligned i)
    (unitsEmb (bank6OK i)) (survivorsEmb (bank6OK i)) x z hx _ j
    ⟨combo6TailIndex i,combo6_tail_bound i⟩ (combo6_survival i j)
    (combo6_exact_mark i j) (combo6_receives i)

/-- Read the same survivor from the rank matrix's inverse receipt permutation. -/
theorem middleRows6_bank_combo_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 6) x)
    (s : Fin 45) (i : Fin 15) (hi : decodeMiddle6 s = .inr i) (j : Fin 28)
    (k : Fin (bank6 i).survivors.length)
    (hk : (bank6Order i).symm j = .inl (.inr k)) :
    box (axis (6:Fin 16)) (middleRows6 x s j) (z (Paired187.Ordinary.mark6 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  have hs := middle6_slot_readback s
  rw [hi] at hs
  change bankSlots6 i = s at hs
  have h := ordinary_combo_bank6_origin x z hx i k
  have hj : bank6Order i (.inl (.inr k)) = j := by
    rw [← hk,(bank6Order i).apply_symm_apply]
  rw [hs,hj] at h
  rw [middleRows6,hi,Sum.elim_inr,hk]
  exact h

#print axioms middleRows6_bank_combo_origin
theorem middleRows6_bank_combo_of_none_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 6) x)
    (s : Fin 45) (i : Fin 15) (hi : decodeMiddle6 s = .inr i) (j : Fin 28)
    (hn : bankRawLabel (bank6OK i) ((bank6Order i).symm j) = none) :
    box (axis (6:Fin 16)) (middleRows6 x s j) (z (Paired187.Ordinary.mark6 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  generalize hk : (bank6Order i).symm j = k at hn
  rcases k with (k|k)|(k|k)
  · simp [bankRawLabel] at hn
  · exact middleRows6_bank_combo_origin x z hx s i hi j k hk
  · simp [bankRawLabel] at hn
  · simp [bankRawLabel] at hn

#print axioms middleRows6_bank_combo_of_none_origin
#print axioms ordinary_combo_bank6_origin
end
end RectangularH3.SmallWide.Paired186.Ordinary
