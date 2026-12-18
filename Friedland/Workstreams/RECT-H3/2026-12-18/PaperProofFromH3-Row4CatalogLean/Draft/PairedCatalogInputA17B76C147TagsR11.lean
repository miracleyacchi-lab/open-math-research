import PairedCatalogInputA17B76C147MiddleR11
import PairedInputA17B76C147RawR11
import PairedCatalogTagValue190

namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R11
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R11
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem unitTag (i : Fin 34) (j : Fin 29) :
    some (unitBlockR11.labels i j).val = (rawLabels (unitSeat i))[j.val]! := by
  have hj : j.val < (unitLabel i).length := by
    have hlen : ∀ i, (unitLabel i).length=29 := by decide +kernel
    rw [hlen]; exact j.isLt
  change some ((unitLabel i)[j.val]'hj)=_
  rw [← getElem!_pos (unitLabel i) j.val hj]
  have hall : ∀ q : Fin 29, some (unitLabel i)[q.val]! = (rawLabels (unitSeat i))[q.val]! := by
    fin_cases i <;> decide +kernel
  exact hall j

set_option maxHeartbeats 1500000 in
private theorem bankTag (i : Fin 19) (j : Fin 29) :
    ((catalogBankR11 i).tag j).map Fin.val = (rawLabels (bankSeat i))[j.val]! := by
  let D := catalogBankR11 i
  let u := D.order.symm j
  have horder : (D.order u).val=(receipt i)[bankCanonicalIndex u]! :=
    bankReceiptOrder_val D.ok (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i) u
  rw [show D.order u=j from Equiv.apply_symm_apply _ _] at horder
  have htag : Pilot17_76_147_R11.rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := tagCheck i u
  rw [← horder,bankCanonicalTag_eq D.ok] at htag
  change (bankRawLabel D.ok u).map Fin.val = _
  rw [← htag]
  have hrows : Pilot17_76_147_R11.rawTag i j.val = (rawLabels (bankSeat i))[j.val]! := by
    have hL : ∀ k : Fin 29, Pilot17_76_147_R11.rawTag i k.val = (rawLabels (bankSeat i))[k.val]! := by
      fin_cases i <;> decide +kernel
    exact hL j
  exact hrows

theorem middleTagValue (s : Fin 53) (j : Fin 29) :
    (middleR11.tag s j).map Fin.val = (rawLabels s)[j.val]! := by
  have hs := seat_readback s
  cases h : middleDecode s with
  | inl i =>
    rw [h] at hs
    change unitSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR11,h,Sum.elim_inl,Option.map_some,hs]
      using unitTag i j
  | inr i =>
    rw [h] at hs
    change bankSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR11,h,Sum.elim_inr,hs] using bankTag i j

theorem tagAgreeR11 (s : Fin 53) (j : Fin 29) : R11.rawTag s j = middleR11.tag s j :=
  rawBands.tag_eq_of_readback 11 rawLabels thirdLabels (by decide) rawChecks thirdLength
    middleR11.tag middleTagValue s j

#print axioms tagAgreeR11
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R11
