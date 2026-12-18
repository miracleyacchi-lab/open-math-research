import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import PilotA17B76C147R1Bank
import PairedInputA17B76C147RawR1
import SplitR2UnitMiddle171

namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R1
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R1
noncomputable section

def unitSeat (i : Fin 35) : Fin 54 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,26,27,28,29,30,31,32,33,34,35,36,37,38,39,42,43,44,45,46] : Array (Fin 54))[i.val]!
def bankSeat (i : Fin 19) : Fin 54 := (#[16,17,18,19,20,21,22,23,24,25,40,41,47,48,49,50,51,52,53] : Array (Fin 54))[i.val]!
def maskedTailNat (i : Fin 19) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,11,16,9,10,11,12,14,15,16] : Array ℕ)[i.val]!
def middleDecode (s : Fin 54) : Fin 35 ⊕ Fin 19 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inl 15,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inr 9,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inl 29,.inr 10,.inr 11,.inl 30,.inl 31,.inl 32,.inl 33,.inl 34,.inr 12,.inr 13,.inr 14,.inr 15,.inr 16,.inr 17,.inr 18] : Array (Fin 35 ⊕ Fin 19))[s.val]!

theorem seat_readback (s : Fin 54) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 35) : List ℕ :=
  match i.val with
  | 0 => [93,94,95,96,97,98,99,100,101,102,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,767,768,709]
  | 1 => [103,104,105,106,107,108,109,110,111,112,752,751,753,754,755,756,757,758,759,760,761,762,763,764,765,766,767,768,710]
  | 2 => [113,114,115,116,117,118,119,120,121,122,753,751,752,754,755,756,757,758,759,760,761,762,763,764,765,766,767,768,711]
  | 3 => [123,124,125,126,127,128,129,130,131,132,754,751,752,753,755,756,757,758,759,760,761,762,763,764,765,766,767,768,712]
  | 4 => [133,134,135,136,137,138,139,140,141,142,755,751,752,753,754,756,757,758,759,760,761,762,763,764,765,766,767,768,713]
  | 5 => [143,144,145,146,147,148,149,150,151,152,756,751,752,753,754,755,757,758,759,760,761,762,763,764,765,766,767,768,714]
  | 6 => [153,154,155,156,157,158,159,160,161,162,757,751,752,753,754,755,756,758,759,760,761,762,763,764,765,766,767,768,715]
  | 7 => [163,164,165,166,167,168,169,170,171,172,758,751,752,753,754,755,756,757,759,760,761,762,763,764,765,766,767,768,716]
  | 8 => [173,174,175,176,177,178,179,180,181,182,759,751,752,753,754,755,756,757,758,760,761,762,763,764,765,766,767,768,717]
  | 9 => [183,184,185,186,187,188,189,190,191,192,760,751,752,753,754,755,756,757,758,759,761,762,763,764,765,766,767,768,718]
  | 10 => [193,194,195,196,197,198,199,200,201,202,761,751,752,753,754,755,756,757,758,759,760,762,763,764,765,766,767,768,733]
  | 11 => [203,204,205,206,207,208,209,210,211,212,762,751,752,753,754,755,756,757,758,759,760,761,763,764,765,766,767,768,734]
  | 12 => [213,214,215,216,217,218,219,220,221,222,763,751,752,753,754,755,756,757,758,759,760,761,762,764,765,766,767,768,735]
  | 13 => [223,224,225,226,227,228,229,230,231,232,764,751,752,753,754,755,756,757,758,759,760,761,762,763,765,766,767,768,736]
  | 14 => [233,234,235,236,237,238,239,240,241,242,765,751,752,753,754,755,756,757,758,759,760,761,762,763,764,766,767,768,737]
  | 15 => [243,244,245,246,247,248,249,250,251,252,766,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,767,768,738]
  | 16 => [360,361,362,363,364,365,366,367,767,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,723,719,720,721]
  | 17 => [368,369,370,371,372,373,374,375,768,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,724,719,720,721]
  | 18 => [376,377,378,379,380,381,382,383,769,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,725,719,720,721]
  | 19 => [384,385,386,387,388,389,390,391,770,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,726,719,720,721]
  | 20 => [392,393,394,395,396,397,398,399,771,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,727,719,720,721]
  | 21 => [400,401,402,403,404,405,406,407,772,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,728,719,720,721]
  | 22 => [408,409,410,411,412,413,414,415,773,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,729,719,720,721]
  | 23 => [416,417,418,419,420,421,422,423,774,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,730,719,720,721]
  | 24 => [424,425,426,427,428,429,430,431,775,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,731,719,720,721]
  | 25 => [432,433,434,435,436,437,438,439,776,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,732,719,720,721]
  | 26 => [440,441,442,443,444,445,446,447,448,449,450,777,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,704]
  | 27 => [451,452,453,454,455,456,457,458,459,460,461,778,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,705]
  | 28 => [462,463,464,465,466,467,468,469,470,471,472,779,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,706]
  | 29 => [473,474,475,476,477,478,479,480,481,482,483,780,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,707]
  | 30 => [507,508,509,510,511,512,513,514,515,516,517,518,793,781,782,783,784,785,786,787,788,789,790,792,746,742,743,744,745]
  | 31 => [519,520,521,522,523,524,525,526,527,528,529,530,531,794,781,782,783,784,785,786,787,788,789,790,792,719,720,721,722]
  | 32 => [532,533,534,535,536,537,538,539,540,541,542,543,544,795,781,782,783,784,785,786,787,788,789,790,792,720,719,721,722]
  | 33 => [545,546,547,548,549,550,551,552,553,554,555,556,557,796,781,782,783,784,785,786,787,788,789,790,792,721,719,720,722]
  | 34 => [558,559,560,561,562,563,564,565,566,567,791,781,782,783,784,785,786,787,788,789,790,750,742,743,744,745,747,748,749]
  | _ => []


abbrev frameR1 : MidFrames 76 mass := catalogFrames massFits massOverlap (1 : Fin 17)

private theorem unitOK (i : Fin 35) : UnitListOK 798 (start 1) (mass 1) 29 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR1 : UnitBlock (I:=Fin 35) (b:=76) (lab roster (1 : Fin 17)) :=
  listedUnitBlock (lab roster 1) (label_readback 1) unitLabel unitOK

def donor (i : Fin 19) : Fin 17 :=
  ⟨owner i % 17,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 19) :
    CatalogBankOK (r:=798) (b:=76) (M:=mass) (next:=next) (donor i) (1 : Fin 17) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 798 76 (mass (donor i)) (mass (next (donor i))) 47
    (mass (donor i)-(76-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 19) : (spec i).receiverStart = start 1 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 19) : next (donor i) ≠ 1 := by
  fin_cases i <;> decide +kernel

def catalogBankR1 (i : Fin 19) : CatalogBank roster next frameR1 (1 : Fin 17) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 1) (label_readback 1) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR1 : CatalogMiddle roster next frameR1 (1 : Fin 17) (Fin 35) (Fin 19) (Fin 54) where
  unit := unitBlockR1
  bank := catalogBankR1
  decode := middleDecode

private theorem bankCutoff (i : Fin 19) : (spec i).cutoff = coreWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankDonorStart (i : Fin 19) : (spec i).donorStart = start (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankSuccessorStart (i : Fin 19) : (spec i).successorStart = start (next (donor i)) := by
  fin_cases i <;> decide +kernel

private theorem tailIndexFits (i : Fin 19) : maskedTailNat i < tailWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem survivalCheck (i : Fin 19) :
    (spec i).survivors.all (fun k => decide (maskedTailNat i ≤ k)) = true := by
  fin_cases i <;> decide +kernel

private theorem maskPaint (i : Fin 19) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 1 := by
  fin_cases i <;> decide +kernel

def maskR1 (i : Fin 19) : CatalogMaskTrace (middleR1.bank i) coreWidth tailWidth ink where
  room := massOverlap (donor i) (next (donor i))
  fit := tailFit (donor i)
  cutoff := bankCutoff i
  frame_eq := rfl
  tail_cap := tailBound (donor i)
  donor_eq := catalog_frozen_donor roster (bankOKActual i) _ (label_readback (donor i)) (bankDonorStart i)
  successor_eq := catalog_frozen_successor roster (bankOKActual i) _ (label_readback (next (donor i)))
    (bankSuccessorStart i)
  tailIndex := ⟨maskedTailNat i,tailIndexFits i⟩
  survives := catalog_survivors_ge (middleR1.bank i) _ (survivalCheck i)
  paints := Fin.ext (maskPaint i)

private theorem mask_ordered_eval_check (i : Fin 19) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 54) (i : Fin 19) (h : middleR1.decode s = .inr i)
    (k : Fin (middleR1.bank i).spec.survivors.length) :
    (thirdData.labels s)[((middleR1.bank i).order (.inl (.inr k))).val]! =
      start (middleR1.bank i).donor + coreWidth (middleR1.bank i).donor
        + (maskR1 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (thirdLabels s)[((middleR1.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR1.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR1
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R1
