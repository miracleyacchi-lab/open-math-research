import PairedComboPhysical188
import PairedBankRaw187
import PairedOrdinaryMiddle14188
import PairedOrdinaryThird14187

namespace RectangularH3.SmallWide.Paired186.Ordinary
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split172 RectangularH3.SmallWide.Split186
noncomputable section

private def combo14TailIndex (i : Fin 17) : ℕ :=
  (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,11,12] : Array ℕ)[i.val]!

private def combo14Band (i : Fin 17) : TailBand 71 mass next coreWidth tailWidth :=
  ⟨bank14Donor i,mass (bank14Donor i) - (71-mass (next (bank14Donor i))),
    by fin_cases i <;> decide,by fin_cases i <;> decide,by fin_cases i <;> decide⟩

private theorem combo14_aligned (i : Fin 17) :
    TailAligned (combo14Band i) (bank14E i) := by
  fin_cases i <;> intro j _hj <;> rfl

private theorem combo14_tail_bound (i : Fin 17) :
    combo14TailIndex i < tailWidth (bank14Donor i) := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 3500000 in
private theorem combo14_survival (i : Fin 17) (j : Fin (bank14 i).survivors.length) :
    combo14TailIndex i ≤ (survivorsEmb (bank14OK i) j).val := by
  fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxHeartbeats 3500000 in
private theorem combo14_exact_mark (i : Fin 17) (j : Fin (bank14 i).survivors.length) :
    (Paired187.Ordinary.mark14 (bankSlots14 i) (bank14Order i (.inl (.inr j)))).val =
      start (bank14Donor i)+coreWidth (bank14Donor i)+combo14TailIndex i := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem combo14_receives (i : Fin 17) :
    ink (bank14Donor i) (tailEval (combo14Band i) ⟨combo14TailIndex i,combo14_tail_bound i⟩)=14 := by
  fin_cases i <;> decide +kernel

/-- Actual mixed-seat survivor in exact forward archive column order. -/
theorem ordinary_combo_bank14_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 14) x)
    (i : Fin 17) (j : Fin (bank14 i).survivors.length) :
    box (axis (14:Fin 16))
      (fun k => eval x (nestedRow (frozenLabels (bank14OK i))
         (bank14S i) (bank14E i) (unitsEmb (bank14OK i)) (survivorsEmb (bank14OK i)) (bank14 i).cutoff
         (.inl (.inr j)) k))
      (z (Paired187.Ordinary.mark14 (bankSlots14 i) (bank14Order i (.inl (.inr j))))) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  rw [bank14_core]
  exact combo_from_labels188 (midFramesFor188 14) 14 (combo14Band i)
    (by fin_cases i <;> decide)
    (frozenLabels (bank14OK i)) (bank14_donor i) (bank14_successor i)
    (bank14S i) rfl (bank14E i) (combo14_aligned i)
    (unitsEmb (bank14OK i)) (survivorsEmb (bank14OK i)) x z hx _ j
    ⟨combo14TailIndex i,combo14_tail_bound i⟩ (combo14_survival i j)
    (combo14_exact_mark i j) (combo14_receives i)

/-- Read the same survivor from the rank matrix's inverse receipt permutation. -/
theorem middleRows14_bank_combo_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 14) x)
    (s : Fin 45) (i : Fin 17) (hi : decodeMiddle14 s = .inr i) (j : Fin 28)
    (k : Fin (bank14 i).survivors.length)
    (hk : (bank14Order i).symm j = .inl (.inr k)) :
    box (axis (14:Fin 16)) (middleRows14 x s j) (z (Paired187.Ordinary.mark14 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  have hs := middle14_slot_readback s
  rw [hi] at hs
  change bankSlots14 i = s at hs
  have h := ordinary_combo_bank14_origin x z hx i k
  have hj : bank14Order i (.inl (.inr k)) = j := by
    rw [← hk,(bank14Order i).apply_symm_apply]
  rw [hs,hj] at h
  rw [middleRows14,hi,Sum.elim_inr,hk]
  exact h

#print axioms middleRows14_bank_combo_origin
theorem middleRows14_bank_combo_of_none_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 14) x)
    (s : Fin 45) (i : Fin 17) (hi : decodeMiddle14 s = .inr i) (j : Fin 28)
    (hn : bankRawLabel (bank14OK i) ((bank14Order i).symm j) = none) :
    box (axis (14:Fin 16)) (middleRows14 x s j) (z (Paired187.Ordinary.mark14 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  generalize hk : (bank14Order i).symm j = k at hn
  rcases k with (k|k)|(k|k)
  · simp [bankRawLabel] at hn
  · exact middleRows14_bank_combo_origin x z hx s i hi j k hk
  · simp [bankRawLabel] at hn
  · simp [bankRawLabel] at hn

#print axioms middleRows14_bank_combo_of_none_origin
#print axioms ordinary_combo_bank14_origin
end
end RectangularH3.SmallWide.Paired186.Ordinary
