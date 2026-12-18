import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import PilotA17B76C147R5Bank
import PairedInputA17B76C147RawR5
import SplitR2UnitMiddle171

namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R5
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R5
noncomputable section

def unitSeat (i : Fin 36) : Fin 53 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,29,30,31,32,33,34,35,36,37,38,39,40,42,43,44,45,46,51,52] : Array (Fin 53))[i.val]!
def bankSeat (i : Fin 17) : Fin 53 := (#[17,18,19,20,21,22,23,24,25,26,27,28,41,47,48,49,50] : Array (Fin 53))[i.val]!
def maskedTailNat (i : Fin 17) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,10,11,13,12,14,15,16] : Array ℕ)[i.val]!
def middleDecode (s : Fin 53) : Fin 36 ⊕ Fin 17 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inl 15,.inl 16,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inr 9,.inr 10,.inr 11,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inr 12,.inl 29,.inl 30,.inl 31,.inl 32,.inl 33,.inr 13,.inr 14,.inr 15,.inr 16,.inl 34,.inl 35] : Array (Fin 36 ⊕ Fin 17))[s.val]!

theorem seat_readback (s : Fin 53) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 36) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,111]
  | 1 => [9,10,11,12,13,14,15,16,17,141,140,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,112]
  | 2 => [18,19,20,21,22,23,24,25,26,142,140,141,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,113]
  | 3 => [27,28,29,30,31,32,33,34,35,143,140,141,142,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,114]
  | 4 => [36,37,38,39,40,41,42,43,44,144,140,141,142,143,145,146,147,148,149,150,151,152,153,154,155,156,157,158,115]
  | 5 => [45,46,47,48,49,50,51,52,53,145,140,141,142,143,144,146,147,148,149,150,151,152,153,154,155,156,157,158,116]
  | 6 => [54,55,56,57,58,59,60,61,62,146,140,141,142,143,144,145,147,148,149,150,151,152,153,154,155,156,157,158,117]
  | 7 => [63,64,65,66,67,68,69,70,71,147,140,141,142,143,144,145,146,148,149,150,151,152,153,154,155,156,157,158,118]
  | 8 => [72,73,74,75,76,77,78,79,80,148,140,141,142,143,144,145,146,147,149,150,151,152,153,154,155,156,157,158,119]
  | 9 => [81,82,83,84,85,86,87,88,89,149,140,141,142,143,144,145,146,147,148,150,151,152,153,154,155,156,157,158,120]
  | 10 => [90,91,92,281,282,283,284,285,286,150,140,141,142,143,144,145,146,147,148,149,151,152,153,154,155,156,157,158,121]
  | 11 => [287,288,289,290,291,292,293,294,295,151,140,141,142,143,144,145,146,147,148,149,150,152,153,154,155,156,157,158,122]
  | 12 => [296,297,298,299,300,301,302,303,304,152,140,141,142,143,144,145,146,147,148,149,150,151,153,154,155,156,157,158,123]
  | 13 => [305,306,307,308,309,310,311,312,313,153,140,141,142,143,144,145,146,147,148,149,150,151,152,154,155,156,157,158,124]
  | 14 => [314,315,316,317,318,319,320,321,322,154,140,141,142,143,144,145,146,147,148,149,150,151,152,153,155,156,157,158,125]
  | 15 => [323,324,325,326,327,328,329,330,331,155,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,156,157,158,126]
  | 16 => [332,333,334,335,336,337,338,339,340,156,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,157,158,127]
  | 17 => [455,456,457,458,459,460,461,462,463,464,157,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,98]
  | 18 => [465,466,467,468,469,470,471,472,473,474,158,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,99]
  | 19 => [475,476,477,478,479,480,481,482,483,484,159,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,100]
  | 20 => [485,486,487,488,489,490,491,492,493,494,160,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,101]
  | 21 => [495,496,497,498,499,500,501,502,503,504,161,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,102]
  | 22 => [505,506,507,508,509,510,511,512,513,514,162,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,103]
  | 23 => [515,516,517,518,519,520,521,522,523,524,163,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,104]
  | 24 => [525,526,527,528,529,530,531,532,533,534,164,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,105]
  | 25 => [535,536,537,538,539,540,541,542,543,544,165,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,106]
  | 26 => [545,546,547,548,549,550,551,552,553,554,166,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,107]
  | 27 => [555,556,557,558,559,560,561,562,563,564,167,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,108]
  | 28 => [565,566,567,568,569,570,571,572,573,574,168,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,109]
  | 29 => [585,586,587,588,589,590,591,592,593,594,595,596,597,598,183,169,170,171,172,173,174,175,176,177,178,179,180,182,94]
  | 30 => [599,600,601,602,603,604,605,606,607,608,609,610,611,612,184,169,170,171,172,173,174,175,176,177,178,179,180,182,95]
  | 31 => [613,614,615,616,617,618,619,620,621,622,623,624,625,626,185,169,170,171,172,173,174,175,176,177,178,179,180,182,96]
  | 32 => [627,628,629,630,631,632,633,634,635,636,637,638,639,640,186,169,170,171,172,173,174,175,176,177,178,179,180,182,97]
  | 33 => [641,642,643,644,645,646,647,648,649,650,651,652,653,654,655,181,169,170,171,172,173,174,175,176,177,178,179,180,93]
  | 34 => [747,748,749,750,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,767,768,769,770,139,134,136,137,138]
  | 35 => [771,772,773,774,775,776,777,778,779,780,781,782,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797,135,134]
  | _ => []


abbrev frameR5 : MidFrames 76 mass := catalogFrames massFits massOverlap (5 : Fin 17)

private theorem unitOK (i : Fin 36) : UnitListOK 798 (start 5) (mass 5) 29 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR5 : UnitBlock (I:=Fin 36) (b:=76) (lab roster (5 : Fin 17)) :=
  listedUnitBlock (lab roster 5) (label_readback 5) unitLabel unitOK

def donor (i : Fin 17) : Fin 17 :=
  ⟨owner i % 17,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 17) :
    CatalogBankOK (r:=798) (b:=76) (M:=mass) (next:=next) (donor i) (5 : Fin 17) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 798 76 (mass (donor i)) (mass (next (donor i))) 47
    (mass (donor i)-(76-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 17) : (spec i).receiverStart = start 5 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 17) : next (donor i) ≠ 5 := by
  fin_cases i <;> decide +kernel

def catalogBankR5 (i : Fin 17) : CatalogBank roster next frameR5 (5 : Fin 17) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 5) (label_readback 5) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR5 : CatalogMiddle roster next frameR5 (5 : Fin 17) (Fin 36) (Fin 17) (Fin 53) where
  unit := unitBlockR5
  bank := catalogBankR5
  decode := middleDecode

private theorem bankCutoff (i : Fin 17) : (spec i).cutoff = coreWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankDonorStart (i : Fin 17) : (spec i).donorStart = start (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankSuccessorStart (i : Fin 17) : (spec i).successorStart = start (next (donor i)) := by
  fin_cases i <;> decide +kernel

private theorem tailIndexFits (i : Fin 17) : maskedTailNat i < tailWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem survivalCheck (i : Fin 17) :
    (spec i).survivors.all (fun k => decide (maskedTailNat i ≤ k)) = true := by
  fin_cases i <;> decide +kernel

private theorem maskPaint (i : Fin 17) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 5 := by
  fin_cases i <;> decide +kernel

def maskR5 (i : Fin 17) : CatalogMaskTrace (middleR5.bank i) coreWidth tailWidth ink where
  room := massOverlap (donor i) (next (donor i))
  fit := tailFit (donor i)
  cutoff := bankCutoff i
  frame_eq := rfl
  tail_cap := tailBound (donor i)
  donor_eq := catalog_frozen_donor roster (bankOKActual i) _ (label_readback (donor i)) (bankDonorStart i)
  successor_eq := catalog_frozen_successor roster (bankOKActual i) _ (label_readback (next (donor i)))
    (bankSuccessorStart i)
  tailIndex := ⟨maskedTailNat i,tailIndexFits i⟩
  survives := catalog_survivors_ge (middleR5.bank i) _ (survivalCheck i)
  paints := Fin.ext (maskPaint i)

private theorem mask_ordered_eval_check (i : Fin 17) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 53) (i : Fin 17) (h : middleR5.decode s = .inr i)
    (k : Fin (middleR5.bank i).spec.survivors.length) :
    (thirdData.labels s)[((middleR5.bank i).order (.inl (.inr k))).val]! =
      start (middleR5.bank i).donor + coreWidth (middleR5.bank i).donor
        + (maskR5 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (thirdLabels s)[((middleR5.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR5.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR5
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R5
