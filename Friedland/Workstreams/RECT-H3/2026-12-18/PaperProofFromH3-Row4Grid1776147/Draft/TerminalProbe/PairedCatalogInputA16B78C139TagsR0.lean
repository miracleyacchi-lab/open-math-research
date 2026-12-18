import PairedCatalogInputA16B78C139MiddleR0
import PairedInputA16B78C139RawR0
import PairedCatalogTagValue190

namespace RectangularH3.SmallWide.Paired186.InputA16B78C139.R0
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot16_78_139_R0
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem unitTag (i : Fin 32) (j : Fin 32) :
    some (unitBlockR0.labels i j).val = (rawLabels (unitSeat i))[j.val]! := by
  have hj : j.val < (unitLabel i).length := by
    have hlen : ∀ i, (unitLabel i).length=32 := by decide +kernel
    rw [hlen]; exact j.isLt
  change some ((unitLabel i)[j.val]'hj)=_
  rw [← getElem!_pos (unitLabel i) j.val hj]
  have hall : ∀ q : Fin 32, some (unitLabel i)[q.val]! = (rawLabels (unitSeat i))[q.val]! := by
    fin_cases i <;> decide +kernel
  exact hall j

set_option maxHeartbeats 1500000 in
private theorem bankTag (i : Fin 14) (j : Fin 32) :
    ((catalogBankR0 i).tag j).map Fin.val = (rawLabels (bankSeat i))[j.val]! := by
  let D := catalogBankR0 i
  let u := D.order.symm j
  have horder : (D.order u).val=(receipt i)[bankCanonicalIndex u]! :=
    bankReceiptOrder_val D.ok (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i) u
  rw [show D.order u=j from Equiv.apply_symm_apply _ _] at horder
  have htag : Pilot16_78_139_R0.rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := tagCheck i u
  rw [← horder,bankCanonicalTag_eq D.ok] at htag
  change (bankRawLabel D.ok u).map Fin.val = _
  rw [← htag]
  have hrows : Pilot16_78_139_R0.rawTag i j.val = (rawLabels (bankSeat i))[j.val]! := by
    have hL : ∀ k : Fin 32, Pilot16_78_139_R0.rawTag i k.val = (rawLabels (bankSeat i))[k.val]! := by
      fin_cases i <;> decide +kernel
    exact hL j
  exact hrows

theorem middleTagValue (s : Fin 46) (j : Fin 32) :
    (middleR0.tag s j).map Fin.val = (rawLabels s)[j.val]! := by
  have hs := seat_readback s
  cases h : middleDecode s with
  | inl i =>
    rw [h] at hs
    change unitSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR0,h,Sum.elim_inl,Option.map_some,hs]
      using unitTag i j
  | inr i =>
    rw [h] at hs
    change bankSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR0,h,Sum.elim_inr,hs] using bankTag i j

theorem tagAgreeR0 (s : Fin 46) (j : Fin 32) : R0.rawTag s j = middleR0.tag s j :=
  rawBands.tag_eq_of_readback 0 rawLabels thirdLabels (by decide) rawChecks thirdLength
    middleR0.tag middleTagValue s j

#print axioms tagAgreeR0
end
end RectangularH3.SmallWide.Paired186.InputA16B78C139.R0
