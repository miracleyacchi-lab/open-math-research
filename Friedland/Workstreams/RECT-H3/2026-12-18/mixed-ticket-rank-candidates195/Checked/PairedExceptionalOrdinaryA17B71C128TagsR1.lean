import PairedCatalogInputA17B71C128MiddleR1
import PairedInputA17B71C128RawR1
import PairedCatalogTagValue190

namespace RectangularH3.SmallWide.Paired186.InputA17B71C128.R1
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_71_128_R1
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem unitTag (i : Fin 29) (j : Fin 29) :
    some (unitBlockR1.labels i j).val = (orderedRaw (unitSeat i))[j.val]! := by
  have hj : j.val < (unitLabel i).length := by
    have hlen : ∀ i, (unitLabel i).length=29 := by decide +kernel
    rw [hlen]; exact j.isLt
  change some ((unitLabel i)[j.val]'hj)=_
  rw [← getElem!_pos (unitLabel i) j.val hj]
  have hall : ∀ q : Fin 29, some (unitLabel i)[q.val]! = (orderedRaw (unitSeat i))[q.val]! := by
    fin_cases i <;> decide +kernel
  exact hall j

set_option maxHeartbeats 1500000 in
private theorem bankTag (i : Fin 13) (j : Fin 29) :
    ((catalogBankR1 i).tag j).map Fin.val = (orderedRaw (bankSeat i))[j.val]! := by
  let D := catalogBankR1 i
  let u := D.order.symm j
  have horder : (D.order u).val=(receipt i)[bankCanonicalIndex u]! :=
    bankReceiptOrder_val D.ok (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i) u
  rw [show D.order u=j from Equiv.apply_symm_apply _ _] at horder
  have htag : Pilot17_71_128_R1.rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := tagCheck i u
  rw [← horder,bankCanonicalTag_eq D.ok] at htag
  change (bankRawLabel D.ok u).map Fin.val = _
  rw [← htag]
  have hrows : Pilot17_71_128_R1.rawTag i j.val = (orderedRaw (bankSeat i))[j.val]! := by
    have hL : ∀ k : Fin 29, Pilot17_71_128_R1.rawTag i k.val = (orderedRaw (bankSeat i))[k.val]! := by
      fin_cases i <;> decide +kernel
    exact hL j
  exact hrows

theorem middleTagValue (s : Fin 42) (j : Fin 29) :
    (middleR1.tag s j).map Fin.val = (orderedRaw s)[j.val]! := by
  have hs := seat_readback s
  cases h : middleDecode s with
  | inl i =>
    rw [h] at hs
    change unitSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR1,h,Sum.elim_inl,Option.map_some,hs]
      using unitTag i j
  | inr i =>
    rw [h] at hs
    change bankSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR1,h,Sum.elim_inr,hs] using bankTag i j

theorem tagAgreeR1 (s : Fin 42) (j : Fin 29) :
    R1.rawTag (ordSeat s) j = middleR1.tag s j := by
  -- Compare option tags at one explicit original slot, with exact Fin values.
  apply Option.map_injective (fun _ _ hv => Fin.ext hv)
  rw [middleTagValue]
  exact rawBands.tag_value 1 rawLabels thirdLabels (by decide) rawChecks thirdLength (ordSeat s) j

#print axioms tagAgreeR1
end
end RectangularH3.SmallWide.Paired186.InputA17B71C128.R1
