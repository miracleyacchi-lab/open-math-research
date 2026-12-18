import PairedComboPhysical188
import PairedBankRaw187
import PairedOrdinaryMiddle13188
import PairedOrdinaryThird13187

namespace RectangularH3.SmallWide.Paired186.Ordinary
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split172 RectangularH3.SmallWide.Split186
noncomputable section

private def combo13TailIndex (i : Fin 17) : ℕ :=
  (#[0,1,2,3,4,5,6,7,8,9,10,13,14,12,13,10,11] : Array ℕ)[i.val]!

private def combo13Band (i : Fin 17) : TailBand 71 mass next coreWidth tailWidth :=
  ⟨bank13Donor i,mass (bank13Donor i) - (71-mass (next (bank13Donor i))),
    by fin_cases i <;> decide,by fin_cases i <;> decide,by fin_cases i <;> decide⟩

private theorem combo13_aligned (i : Fin 17) :
    TailAligned (combo13Band i) (bank13E i) := by
  fin_cases i <;> intro j _hj <;> rfl

private theorem combo13_tail_bound (i : Fin 17) :
    combo13TailIndex i < tailWidth (bank13Donor i) := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 3500000 in
private theorem combo13_survival (i : Fin 17) (j : Fin (bank13 i).survivors.length) :
    combo13TailIndex i ≤ (survivorsEmb (bank13OK i) j).val := by
  fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxHeartbeats 3500000 in
private theorem combo13_exact_mark (i : Fin 17) (j : Fin (bank13 i).survivors.length) :
    (Paired187.Ordinary.mark13 (bankSlots13 i) (bank13Order i (.inl (.inr j)))).val =
      start (bank13Donor i)+coreWidth (bank13Donor i)+combo13TailIndex i := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem combo13_receives (i : Fin 17) :
    ink (bank13Donor i) (tailEval (combo13Band i) ⟨combo13TailIndex i,combo13_tail_bound i⟩)=13 := by
  fin_cases i <;> decide +kernel

/-- Actual mixed-seat survivor in exact forward archive column order. -/
theorem ordinary_combo_bank13_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 13) x)
    (i : Fin 17) (j : Fin (bank13 i).survivors.length) :
    box (axis (13:Fin 16))
      (fun k => eval x (nestedRow (frozenLabels (bank13OK i))
         (bank13S i) (bank13E i) (unitsEmb (bank13OK i)) (survivorsEmb (bank13OK i)) (bank13 i).cutoff
         (.inl (.inr j)) k))
      (z (Paired187.Ordinary.mark13 (bankSlots13 i) (bank13Order i (.inl (.inr j))))) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  rw [bank13_core]
  exact combo_from_labels188 (midFramesFor188 13) 13 (combo13Band i)
    (by fin_cases i <;> decide)
    (frozenLabels (bank13OK i)) (bank13_donor i) (bank13_successor i)
    (bank13S i) rfl (bank13E i) (combo13_aligned i)
    (unitsEmb (bank13OK i)) (survivorsEmb (bank13OK i)) x z hx _ j
    ⟨combo13TailIndex i,combo13_tail_bound i⟩ (combo13_survival i j)
    (combo13_exact_mark i j) (combo13_receives i)

/-- Read the same survivor from the rank matrix's inverse receipt permutation. -/
theorem middleRows13_bank_combo_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 13) x)
    (s : Fin 45) (i : Fin 17) (hi : decodeMiddle13 s = .inr i) (j : Fin 28)
    (k : Fin (bank13 i).survivors.length)
    (hk : (bank13Order i).symm j = .inl (.inr k)) :
    box (axis (13:Fin 16)) (middleRows13 x s j) (z (Paired187.Ordinary.mark13 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  have hs := middle13_slot_readback s
  rw [hi] at hs
  change bankSlots13 i = s at hs
  have h := ordinary_combo_bank13_origin x z hx i k
  have hj : bank13Order i (.inl (.inr k)) = j := by
    rw [← hk,(bank13Order i).apply_symm_apply]
  rw [hs,hj] at h
  rw [middleRows13,hi,Sum.elim_inr,hk]
  exact h

#print axioms middleRows13_bank_combo_origin
theorem middleRows13_bank_combo_of_none_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 13) x)
    (s : Fin 45) (i : Fin 17) (hi : decodeMiddle13 s = .inr i) (j : Fin 28)
    (hn : bankRawLabel (bank13OK i) ((bank13Order i).symm j) = none) :
    box (axis (13:Fin 16)) (middleRows13 x s j) (z (Paired187.Ordinary.mark13 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  generalize hk : (bank13Order i).symm j = k at hn
  rcases k with (k|k)|(k|k)
  · simp [bankRawLabel] at hn
  · exact middleRows13_bank_combo_origin x z hx s i hi j k hk
  · simp [bankRawLabel] at hn
  · simp [bankRawLabel] at hn

#print axioms middleRows13_bank_combo_of_none_origin
#print axioms ordinary_combo_bank13_origin
end
end RectangularH3.SmallWide.Paired186.Ordinary
