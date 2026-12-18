import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import PilotA17B71C128R1Bank
import PairedInputA17B71C128RawR1
import SplitR2UnitMiddle171

namespace RectangularH3.SmallWide.Paired186.InputA17B71C128.R1
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_71_128_R1
noncomputable section


def ordSeat (s : Fin 42) : Fin 44 :=
  (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,38,39,40,41,42,43] : Array (Fin 44))[s.val]!

def orderedThird (s : Fin 42) : List ℕ := thirdLabels (ordSeat s)
def orderedRaw (s : Fin 42) : List (Option ℕ) := rawLabels (ordSeat s)

def unitSeat (i : Fin 29) : Fin 42 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28] : Array (Fin 42))[i.val]!
def bankSeat (i : Fin 13) : Fin 42 := (#[29,30,31,32,33,34,35,36,37,38,39,40,41] : Array (Fin 42))[i.val]!
def maskedTailNat (i : Fin 13) : ℕ := (#[0,1,2,3,4,5,6,11,7,8,9,10,6] : Array ℕ)[i.val]!
def middleDecode (s : Fin 42) : Fin 29 ⊕ Fin 13 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inr 9,.inr 10,.inr 11,.inr 12] : Array (Fin 29 ⊕ Fin 13))[s.val]!

theorem seat_readback (s : Fin 42) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 29) : List ℕ :=
  match i.val with
  | 0 => [84,85,86,87,88,89,90,91,92,93,94,95,679,680,681,682,683,684,685,686,687,688,689,690,691,692,693,650,651]
  | 1 => [96,97,98,99,100,101,102,103,104,105,106,107,680,679,681,682,683,684,685,686,687,688,689,690,691,692,693,651,650]
  | 2 => [108,109,110,111,112,113,114,115,116,117,118,119,681,679,680,682,683,684,685,686,687,688,689,690,691,692,693,652,650]
  | 3 => [120,121,122,123,124,125,126,127,128,129,130,131,682,679,680,681,683,684,685,686,687,688,689,690,691,692,693,653,650]
  | 4 => [132,133,134,135,136,137,138,139,140,141,142,143,683,679,680,681,682,684,685,686,687,688,689,690,691,692,693,654,650]
  | 5 => [144,145,146,147,148,149,150,151,152,153,154,155,684,679,680,681,682,683,685,686,687,688,689,690,691,692,693,655,650]
  | 6 => [156,157,158,159,160,161,162,163,164,165,166,167,685,679,680,681,682,683,684,686,687,688,689,690,691,692,693,656,650]
  | 7 => [168,169,170,171,172,173,174,175,176,177,178,179,686,679,680,681,682,683,684,685,687,688,689,690,691,692,693,657,650]
  | 8 => [180,181,182,183,184,185,186,187,188,189,190,191,687,679,680,681,682,683,684,685,686,688,689,690,691,692,693,658,650]
  | 9 => [192,193,194,195,196,197,198,199,200,201,202,203,688,679,680,681,682,683,684,685,686,687,689,690,691,692,693,659,650]
  | 10 => [204,205,206,207,208,209,210,211,212,213,214,215,689,679,680,681,682,683,684,685,686,687,688,690,691,692,693,660,650]
  | 11 => [216,217,218,219,220,221,222,223,224,225,226,227,690,679,680,681,682,683,684,685,686,687,688,689,691,692,693,661,650]
  | 12 => [228,229,230,231,232,233,234,235,236,237,238,239,691,679,680,681,682,683,684,685,686,687,688,689,690,692,693,662,650]
  | 13 => [240,241,242,243,244,245,246,247,248,249,250,251,692,679,680,681,682,683,684,685,686,687,688,689,690,691,693,663,650]
  | 14 => [252,253,254,255,256,257,258,259,260,261,262,263,693,679,680,681,682,683,684,685,686,687,688,689,690,691,692,664,650]
  | 15 => [264,265,266,267,268,269,270,271,272,273,274,275,276,694,679,680,681,682,683,684,685,686,687,688,689,690,691,692,637]
  | 16 => [277,278,279,280,281,282,283,284,285,286,287,288,289,695,679,680,681,682,683,684,685,686,687,688,689,690,691,692,638]
  | 17 => [290,291,292,293,294,295,296,297,298,299,300,301,302,696,679,680,681,682,683,684,685,686,687,688,689,690,691,692,639]
  | 18 => [303,304,305,306,307,308,309,310,311,312,313,314,315,697,679,680,681,682,683,684,685,686,687,688,689,690,691,692,640]
  | 19 => [316,317,318,319,320,321,322,323,324,325,326,327,328,698,679,680,681,682,683,684,685,686,687,688,689,690,691,692,641]
  | 20 => [329,330,331,332,333,334,335,336,337,338,339,340,341,699,679,680,681,682,683,684,685,686,687,688,689,690,691,692,642]
  | 21 => [342,343,344,345,346,347,348,349,350,351,352,353,354,700,679,680,681,682,683,684,685,686,687,688,689,690,691,692,643]
  | 22 => [355,356,357,358,359,360,361,362,363,364,365,366,367,701,679,680,681,682,683,684,685,686,687,688,689,690,691,692,644]
  | 23 => [368,369,370,371,372,373,374,375,376,377,378,379,380,702,679,680,681,682,683,684,685,686,687,688,689,690,691,692,645]
  | 24 => [381,382,383,384,385,386,387,388,389,390,391,392,393,703,679,680,681,682,683,684,685,686,687,688,689,690,691,692,646]
  | 25 => [394,395,396,397,398,399,400,401,402,403,404,405,406,704,679,680,681,682,683,684,685,686,687,688,689,690,691,692,647]
  | 26 => [407,408,409,410,411,412,413,414,415,416,417,418,419,705,679,680,681,682,683,684,685,686,687,688,689,690,691,692,648]
  | 27 => [420,421,422,423,424,425,426,427,428,429,430,431,432,706,679,680,681,682,683,684,685,686,687,688,689,690,691,692,649]
  | 28 => [433,434,435,436,437,438,439,440,441,442,443,444,445,707,679,680,681,682,683,684,685,686,687,688,689,690,691,692,665]
  | _ => []


abbrev frameR1 : MidFrames 71 mass := catalogFrames massFits massOverlap (1 : Fin 17)

private theorem unitOK (i : Fin 29) : UnitListOK 722 (start 1) (mass 1) 29 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR1 : UnitBlock (I:=Fin 29) (b:=71) (lab roster (1 : Fin 17)) :=
  listedUnitBlock (lab roster 1) (label_readback 1) unitLabel unitOK

def donor (i : Fin 13) : Fin 17 :=
  ⟨owner i % 17,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 13) :
    CatalogBankOK (r:=722) (b:=71) (M:=mass) (next:=next) (donor i) (1 : Fin 17) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 722 71 (mass (donor i)) (mass (next (donor i))) 42
    (mass (donor i)-(71-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 13) : (spec i).receiverStart = start 1 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 13) : next (donor i) ≠ 1 := by
  fin_cases i <;> decide +kernel

def catalogBankR1 (i : Fin 13) : CatalogBank roster next frameR1 (1 : Fin 17) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 1) (label_readback 1) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR1 : CatalogMiddle roster next frameR1 (1 : Fin 17) (Fin 29) (Fin 13) (Fin 42) where
  unit := unitBlockR1
  bank := catalogBankR1
  decode := middleDecode

private theorem bankCutoff (i : Fin 13) : (spec i).cutoff = coreWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankDonorStart (i : Fin 13) : (spec i).donorStart = start (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankSuccessorStart (i : Fin 13) : (spec i).successorStart = start (next (donor i)) := by
  fin_cases i <;> decide +kernel

private theorem tailIndexFits (i : Fin 13) : maskedTailNat i < tailWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem survivalCheck (i : Fin 13) :
    (spec i).survivors.all (fun k => decide (maskedTailNat i ≤ k)) = true := by
  fin_cases i <;> decide +kernel

private theorem maskPaint (i : Fin 13) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 1 := by
  fin_cases i <;> decide +kernel

def maskR1 (i : Fin 13) : CatalogMaskTrace (middleR1.bank i) coreWidth tailWidth ink where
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

private theorem mask_ordered_eval_check (i : Fin 13) :
    ∀ k : Fin (spec i).survivors.length,
      (orderedThird (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 42) (i : Fin 13) (h : middleR1.decode s = .inr i)
    (k : Fin (middleR1.bank i).spec.survivors.length) :
    (orderedThird s)[((middleR1.bank i).order (.inl (.inr k))).val]! =
      start (middleR1.bank i).donor + coreWidth (middleR1.bank i).donor
        + (maskR1 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (orderedThird s)[((middleR1.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR1.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR1
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA17B71C128.R1
