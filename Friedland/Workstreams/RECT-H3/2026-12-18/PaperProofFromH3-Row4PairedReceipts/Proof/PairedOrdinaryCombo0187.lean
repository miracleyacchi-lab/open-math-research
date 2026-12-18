import PairedOrdinaryComboRows0187
import PairedOrdinaryProject0187

namespace RectangularH3.SmallWide.Paired186.Ordinary
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split172 RectangularH3.SmallWide.Split186
noncomputable section

theorem middleRows0_bank_combo_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next midFrames0 x)
    (s : Fin 44) (i : Fin 12) (hi : decodeMiddle0 s = .inr i) (j : Fin 28)
    (k : Fin (bank0 i).survivors.length)
    (hk : (bank0Order i).symm j = .inl (.inr k)) :
    box (axis (0 : Fin 16)) (middleRows0 x s j) (z (mark0 s j)) ∈
      sameRaw roster next addr0 (middleRaw x) z := by
  have hs := middle0_slot_readback s
  rw [hi] at hs
  change bankSlots0 i = s at hs
  have h := ordinary_combo_bank0_origin x z hx i k
  have hj : bank0Order i (.inl (.inr k)) = j := by
    rw [← hk,(bank0Order i).apply_symm_apply]
  rw [hs,hj] at h
  rw [middleRows0,hi,Sum.elim_inr,hk]
  exact h

#print axioms middleRows0_bank_combo_origin
end
end RectangularH3.SmallWide.Paired186.Ordinary
