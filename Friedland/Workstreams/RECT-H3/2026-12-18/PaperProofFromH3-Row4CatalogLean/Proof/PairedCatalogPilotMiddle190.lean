import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import Pilot1776147R0Bank
import PairedInputA17B76C147RawR0
import SplitR2UnitMiddle171

namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R0
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R0
noncomputable section

def unitSeat (i : Fin 33) : Fin 54 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,24,25,26,27,28,29,30,31,32,33,34,35,36,37,40,41,42,46] : Array (Fin 54))[i.val]!
def bankSeat (i : Fin 21) : Fin 54 := (#[15,16,17,18,19,20,21,22,23,38,39,43,44,45,47,48,49,50,51,52,53] : Array (Fin 54))[i.val]!
def maskedTailNat (i : Fin 21) : ℕ := (#[0,1,2,3,4,5,6,7,8,13,17,15,16,17,7,9,10,11,12,13,14] : Array ℕ)[i.val]!
def middleDecode (s : Fin 54) : Fin 33 ⊕ Fin 21 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inr 9,.inr 10,.inl 29,.inl 30,.inl 31,.inr 11,.inr 12,.inr 13,.inl 32,.inr 14,.inr 15,.inr 16,.inr 17,.inr 18,.inr 19,.inr 20] : Array (Fin 33 ⊕ Fin 21))[s.val]!

theorem seat_readback (s : Fin 54) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 33) : List ℕ :=
  match i.val with
  | 0 => [46,47,48,49,50,51,52,53,54,55,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,719,720,721,722,660]
  | 1 => [56,57,58,59,60,61,62,63,64,65,705,704,706,707,708,709,710,711,712,713,714,715,716,717,718,719,720,721,722,661]
  | 2 => [66,67,68,69,70,71,72,73,74,75,706,704,705,707,708,709,710,711,712,713,714,715,716,717,718,719,720,721,722,662]
  | 3 => [76,77,78,79,80,81,82,83,84,85,707,704,705,706,708,709,710,711,712,713,714,715,716,717,718,719,720,721,722,663]
  | 4 => [86,87,88,89,90,91,92,93,94,95,708,704,705,706,707,709,710,711,712,713,714,715,716,717,718,719,720,721,722,664]
  | 5 => [96,97,98,99,100,101,102,103,104,105,709,704,705,706,707,708,710,711,712,713,714,715,716,717,718,719,720,721,722,665]
  | 6 => [106,107,108,109,110,111,112,113,114,115,710,704,705,706,707,708,709,711,712,713,714,715,716,717,718,719,720,721,722,666]
  | 7 => [116,117,118,119,120,121,122,123,124,125,711,704,705,706,707,708,709,710,712,713,714,715,716,717,718,719,720,721,722,667]
  | 8 => [126,127,128,129,130,131,132,133,134,135,712,704,705,706,707,708,709,710,711,713,714,715,716,717,718,719,720,721,722,668]
  | 9 => [136,137,138,139,140,141,142,143,144,145,713,704,705,706,707,708,709,710,711,712,714,715,716,717,718,719,720,721,722,669]
  | 10 => [146,147,148,149,150,151,152,153,154,155,714,704,705,706,707,708,709,710,711,712,713,715,716,717,718,719,720,721,722,686]
  | 11 => [156,157,158,159,160,161,162,163,164,165,715,704,705,706,707,708,709,710,711,712,713,714,716,717,718,719,720,721,722,687]
  | 12 => [166,167,168,169,170,171,172,173,174,175,716,704,705,706,707,708,709,710,711,712,713,714,715,717,718,719,720,721,722,688]
  | 13 => [176,177,178,179,180,181,182,183,184,185,717,704,705,706,707,708,709,710,711,712,713,714,715,716,718,719,720,721,722,689]
  | 14 => [186,187,188,189,190,191,192,193,194,195,718,704,705,706,707,708,709,710,711,712,713,714,715,716,717,719,720,721,722,690]
  | 15 => [293,294,295,296,297,298,299,300,719,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,676,670,671,672,673,674]
  | 16 => [301,302,303,304,305,306,307,308,720,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,677,670,671,672,673,674]
  | 17 => [309,310,311,312,313,314,315,316,721,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,678,670,671,672,673,674]
  | 18 => [317,318,319,320,321,322,323,324,722,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,679,670,671,672,673,674]
  | 19 => [325,326,327,328,329,330,331,332,723,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,680,670,671,672,673,674]
  | 20 => [333,334,335,336,337,338,339,340,724,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,681,670,671,672,673,674]
  | 21 => [341,342,343,344,345,346,347,348,725,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,682,670,671,672,673,674]
  | 22 => [349,350,351,352,353,354,355,356,726,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,683,670,671,672,673,674]
  | 23 => [357,358,359,360,361,362,363,364,727,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,684,670,671,672,673,674]
  | 24 => [365,366,367,368,369,370,371,372,728,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,685,670,671,672,673,674]
  | 25 => [373,374,375,376,377,378,379,380,381,382,383,384,729,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,694,693]
  | 26 => [385,386,387,388,389,390,391,392,393,394,395,396,397,730,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,657]
  | 27 => [398,399,400,401,402,403,404,405,406,407,408,409,410,731,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,658]
  | 28 => [411,412,413,414,415,416,417,418,419,420,421,422,423,732,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,659]
  | 29 => [445,446,447,448,449,450,451,452,453,454,455,456,457,747,733,734,735,736,737,738,739,740,741,746,671,670,672,673,674,675]
  | 30 => [458,459,460,461,462,463,464,465,466,467,468,469,470,748,733,734,735,736,737,738,739,740,741,746,672,670,671,673,674,675]
  | 31 => [471,472,473,474,475,476,477,478,479,480,481,482,483,749,733,734,735,736,737,738,739,740,741,746,673,670,671,672,674,675]
  | 32 => [511,512,513,514,515,516,517,518,519,520,521,522,523,524,745,733,734,735,736,737,738,739,740,741,670,671,672,673,674,675]
  | _ => []


abbrev frameR0 : MidFrames 76 mass := catalogFrames massFits massOverlap (0 : Fin 17)

private theorem unitOK (i : Fin 33) : UnitListOK 798 (start 0) (mass 0) 30 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR0 : UnitBlock (I:=Fin 33) (b:=76) (lab roster (0 : Fin 17)) :=
  listedUnitBlock (lab roster 0) (label_readback 0) unitLabel unitOK

def donor (i : Fin 21) : Fin 17 :=
  ⟨owner i % 17,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 21) :
    CatalogBankOK (r:=798) (b:=76) (M:=mass) (next:=next) (donor i) (0 : Fin 17) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 798 76 (mass (donor i)) (mass (next (donor i))) 46
    (mass (donor i)-(76-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 21) : (spec i).receiverStart = start 0 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 21) : next (donor i) ≠ 0 := by
  fin_cases i <;> decide +kernel

def catalogBankR0 (i : Fin 21) : CatalogBank roster next frameR0 (0 : Fin 17) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 0) (label_readback 0) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR0 : CatalogMiddle roster next frameR0 (0 : Fin 17) (Fin 33) (Fin 21) (Fin 54) where
  unit := unitBlockR0
  bank := catalogBankR0
  decode := middleDecode

private theorem bankCutoff (i : Fin 21) : (spec i).cutoff = coreWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankDonorStart (i : Fin 21) : (spec i).donorStart = start (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankSuccessorStart (i : Fin 21) : (spec i).successorStart = start (next (donor i)) := by
  fin_cases i <;> decide +kernel

private theorem tailIndexFits (i : Fin 21) : maskedTailNat i < tailWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem survivalCheck (i : Fin 21) :
    (spec i).survivors.all (fun k => decide (maskedTailNat i ≤ k)) = true := by
  fin_cases i <;> decide +kernel

private theorem maskPaint (i : Fin 21) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 0 := by
  fin_cases i <;> decide +kernel

def maskR0 (i : Fin 21) : CatalogMaskTrace (middleR0.bank i) coreWidth tailWidth ink where
  room := massOverlap (donor i) (next (donor i))
  fit := tailFit (donor i)
  cutoff := bankCutoff i
  frame_eq := rfl
  tail_cap := tailBound (donor i)
  donor_eq := catalog_frozen_donor roster (bankOKActual i) _ (label_readback (donor i)) (bankDonorStart i)
  successor_eq := catalog_frozen_successor roster (bankOKActual i) _ (label_readback (next (donor i)))
    (bankSuccessorStart i)
  tailIndex := ⟨maskedTailNat i,tailIndexFits i⟩
  survives := catalog_survivors_ge (middleR0.bank i) _ (survivalCheck i)
  paints := Fin.ext (maskPaint i)

private theorem mask_ordered_eval_check (i : Fin 21) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 54) (i : Fin 21) (h : middleR0.decode s = .inr i)
    (k : Fin (middleR0.bank i).spec.survivors.length) :
    (thirdData.labels s)[((middleR0.bank i).order (.inl (.inr k))).val]! =
      start (middleR0.bank i).donor + coreWidth (middleR0.bank i).donor
        + (maskR0 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (thirdLabels s)[((middleR0.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR0.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR0
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R0
