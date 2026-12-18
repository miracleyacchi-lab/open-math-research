import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import PilotA17B76C147R8Bank
import PairedInputA17B76C147RawR8
import SplitR2UnitMiddle171

namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R8
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R8
noncomputable section

def unitSeat (i : Fin 38) : Fin 53 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,52] : Array (Fin 53))[i.val]!
def bankSeat (i : Fin 15) : Fin 53 := (#[16,17,18,19,20,21,22,23,24,25,47,48,49,50,51] : Array (Fin 53))[i.val]!
def maskedTailNat (i : Fin 15) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,11,12,14,15,16] : Array ℕ)[i.val]!
def middleDecode (s : Fin 53) : Fin 38 ⊕ Fin 15 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inl 15,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inr 9,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inl 29,.inl 30,.inl 31,.inl 32,.inl 33,.inl 34,.inl 35,.inl 36,.inr 10,.inr 11,.inr 12,.inr 13,.inr 14,.inl 37] : Array (Fin 38 ⊕ Fin 15))[s.val]!

theorem seat_readback (s : Fin 53) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 38) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,241]
  | 1 => [9,10,11,12,13,14,15,16,17,282,281,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,242]
  | 2 => [18,19,20,21,22,23,24,25,26,283,281,282,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,243]
  | 3 => [27,28,29,30,31,32,33,34,35,284,281,282,283,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,244]
  | 4 => [36,37,38,39,40,41,42,43,44,285,281,282,283,284,286,287,288,289,290,291,292,293,294,295,296,297,298,299,245]
  | 5 => [45,46,47,48,49,50,51,52,53,286,281,282,283,284,285,287,288,289,290,291,292,293,294,295,296,297,298,299,246]
  | 6 => [54,55,56,57,58,59,60,61,62,287,281,282,283,284,285,286,288,289,290,291,292,293,294,295,296,297,298,299,247]
  | 7 => [63,64,65,66,67,68,69,70,71,288,281,282,283,284,285,286,287,289,290,291,292,293,294,295,296,297,298,299,248]
  | 8 => [72,73,74,75,76,77,78,79,80,289,281,282,283,284,285,286,287,288,290,291,292,293,294,295,296,297,298,299,249]
  | 9 => [81,82,83,84,85,86,87,88,89,290,281,282,283,284,285,286,287,288,289,291,292,293,294,295,296,297,298,299,263]
  | 10 => [90,91,92,93,94,95,96,97,98,291,281,282,283,284,285,286,287,288,289,290,292,293,294,295,296,297,298,299,264]
  | 11 => [99,100,101,102,103,104,105,106,107,292,281,282,283,284,285,286,287,288,289,290,291,293,294,295,296,297,298,299,265]
  | 12 => [108,109,110,111,112,113,114,115,116,293,281,282,283,284,285,286,287,288,289,290,291,292,294,295,296,297,298,299,266]
  | 13 => [117,118,119,120,121,122,123,124,125,294,281,282,283,284,285,286,287,288,289,290,291,292,293,295,296,297,298,299,267]
  | 14 => [126,127,128,129,130,131,132,133,134,295,281,282,283,284,285,286,287,288,289,290,291,292,293,294,296,297,298,299,268]
  | 15 => [135,136,137,138,139,140,141,142,143,296,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,297,298,299,269]
  | 16 => [428,429,430,431,432,433,434,435,298,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,299,259,250,251]
  | 17 => [436,437,438,439,440,441,442,443,299,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,298,260,250,251]
  | 18 => [444,445,446,447,448,449,450,451,300,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,298,261,250,251]
  | 19 => [452,453,454,455,456,457,458,459,301,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,298,262,250,251]
  | 20 => [460,461,462,463,464,465,466,467,302,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,298,276,274,275]
  | 21 => [468,469,470,471,472,473,474,475,476,477,303,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,298,234]
  | 22 => [478,479,480,481,482,483,484,485,486,487,304,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,298,235]
  | 23 => [488,489,490,491,492,493,494,495,496,497,305,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,298,236]
  | 24 => [498,499,500,501,502,503,504,505,506,507,306,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,298,237]
  | 25 => [508,509,510,511,512,513,514,515,516,517,307,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,298,238]
  | 26 => [518,519,520,521,522,523,524,525,526,527,308,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,298,239]
  | 27 => [528,529,530,531,532,533,534,535,536,537,309,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,298,240]
  | 28 => [538,539,540,541,542,543,544,545,546,297,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,258,250,251]
  | 29 => [547,548,549,550,551,552,553,554,555,556,557,558,559,560,561,320,310,311,312,313,314,315,316,317,318,319,250,251,252]
  | 30 => [562,563,564,565,566,567,568,569,570,571,572,573,574,575,576,321,310,311,312,313,314,315,316,317,318,319,251,250,252]
  | 31 => [577,578,579,580,581,582,583,584,585,586,587,588,589,590,591,322,310,311,312,313,314,315,316,317,318,319,252,250,251]
  | 32 => [592,593,594,595,596,597,598,599,600,601,602,603,604,605,606,323,310,311,312,313,314,315,316,317,318,319,253,250,251]
  | 33 => [607,608,609,610,611,612,613,614,615,616,617,618,619,620,621,324,310,311,312,313,314,315,316,317,318,319,254,250,251]
  | 34 => [622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,325,310,311,312,313,314,315,316,317,318,319,255,250,251]
  | 35 => [637,638,639,640,641,642,643,644,645,646,647,648,649,650,651,326,310,311,312,313,314,315,316,317,318,319,256,250,251]
  | 36 => [652,653,654,655,656,657,658,659,660,661,662,663,664,665,666,327,310,311,312,313,314,315,316,317,318,319,257,250,251]
  | 37 => [775,776,777,778,779,780,781,782,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797,280,274,275,277,278,279]
  | _ => []


abbrev frameR8 : MidFrames 76 mass := catalogFrames massFits massOverlap (8 : Fin 17)

private theorem unitOK (i : Fin 38) : UnitListOK 798 (start 8) (mass 8) 29 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR8 : UnitBlock (I:=Fin 38) (b:=76) (lab roster (8 : Fin 17)) :=
  listedUnitBlock (lab roster 8) (label_readback 8) unitLabel unitOK

def donor (i : Fin 15) : Fin 17 :=
  ⟨owner i % 17,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 15) :
    CatalogBankOK (r:=798) (b:=76) (M:=mass) (next:=next) (donor i) (8 : Fin 17) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 798 76 (mass (donor i)) (mass (next (donor i))) 47
    (mass (donor i)-(76-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 15) : (spec i).receiverStart = start 8 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 15) : next (donor i) ≠ 8 := by
  fin_cases i <;> decide +kernel

def catalogBankR8 (i : Fin 15) : CatalogBank roster next frameR8 (8 : Fin 17) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 8) (label_readback 8) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR8 : CatalogMiddle roster next frameR8 (8 : Fin 17) (Fin 38) (Fin 15) (Fin 53) where
  unit := unitBlockR8
  bank := catalogBankR8
  decode := middleDecode

private theorem bankCutoff (i : Fin 15) : (spec i).cutoff = coreWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankDonorStart (i : Fin 15) : (spec i).donorStart = start (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankSuccessorStart (i : Fin 15) : (spec i).successorStart = start (next (donor i)) := by
  fin_cases i <;> decide +kernel

private theorem tailIndexFits (i : Fin 15) : maskedTailNat i < tailWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem survivalCheck (i : Fin 15) :
    (spec i).survivors.all (fun k => decide (maskedTailNat i ≤ k)) = true := by
  fin_cases i <;> decide +kernel

private theorem maskPaint (i : Fin 15) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 8 := by
  fin_cases i <;> decide +kernel

def maskR8 (i : Fin 15) : CatalogMaskTrace (middleR8.bank i) coreWidth tailWidth ink where
  room := massOverlap (donor i) (next (donor i))
  fit := tailFit (donor i)
  cutoff := bankCutoff i
  frame_eq := rfl
  tail_cap := tailBound (donor i)
  donor_eq := catalog_frozen_donor roster (bankOKActual i) _ (label_readback (donor i)) (bankDonorStart i)
  successor_eq := catalog_frozen_successor roster (bankOKActual i) _ (label_readback (next (donor i)))
    (bankSuccessorStart i)
  tailIndex := ⟨maskedTailNat i,tailIndexFits i⟩
  survives := catalog_survivors_ge (middleR8.bank i) _ (survivalCheck i)
  paints := Fin.ext (maskPaint i)

private theorem mask_ordered_eval_check (i : Fin 15) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 53) (i : Fin 15) (h : middleR8.decode s = .inr i)
    (k : Fin (middleR8.bank i).spec.survivors.length) :
    (thirdData.labels s)[((middleR8.bank i).order (.inl (.inr k))).val]! =
      start (middleR8.bank i).donor + coreWidth (middleR8.bank i).donor
        + (maskR8 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (thirdLabels s)[((middleR8.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR8.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR8
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R8
