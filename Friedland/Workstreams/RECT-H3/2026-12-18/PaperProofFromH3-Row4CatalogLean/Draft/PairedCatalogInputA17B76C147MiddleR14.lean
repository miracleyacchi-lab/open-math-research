import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import PilotA17B76C147R14Bank
import PairedInputA17B76C147RawR14
import SplitR2UnitMiddle171

namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R14
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R14
noncomputable section

def unitSeat (i : Fin 34) : Fin 53 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,42,43,44,45,46] : Array (Fin 53))[i.val]!
def bankSeat (i : Fin 19) : Fin 53 := (#[14,15,16,17,18,19,20,21,37,38,39,40,41,47,48,49,50,51,52] : Array (Fin 53))[i.val]!
def maskedTailNat (i : Fin 19) : ℕ := (#[0,1,2,3,4,5,6,7,16,17,15,16,17,8,10,11,12,13,14] : Array ℕ)[i.val]!
def middleDecode (s : Fin 53) : Fin 34 ⊕ Fin 19 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inr 8,.inr 9,.inr 10,.inr 11,.inr 12,.inl 29,.inl 30,.inl 31,.inl 32,.inl 33,.inr 13,.inr 14,.inr 15,.inr 16,.inr 17,.inr 18] : Array (Fin 34 ⊕ Fin 19))[s.val]!

theorem seat_readback (s : Fin 53) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 34) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,563,564,565,566,567,568,569,570,571,572,573,574,575,576,577,578,579,580,581,522]
  | 1 => [9,10,11,12,13,14,15,16,17,564,563,565,566,567,568,569,570,571,572,573,574,575,576,577,578,579,580,581,523]
  | 2 => [18,19,20,21,22,23,24,25,26,565,563,564,566,567,568,569,570,571,572,573,574,575,576,577,578,579,580,581,524]
  | 3 => [27,28,29,30,31,32,33,34,35,566,563,564,565,567,568,569,570,571,572,573,574,575,576,577,578,579,580,581,525]
  | 4 => [36,37,38,39,40,41,42,43,44,567,563,564,565,566,568,569,570,571,572,573,574,575,576,577,578,579,580,581,526]
  | 5 => [45,46,47,48,49,50,51,52,53,568,563,564,565,566,567,569,570,571,572,573,574,575,576,577,578,579,580,581,527]
  | 6 => [54,55,56,57,58,59,60,61,62,569,563,564,565,566,567,568,570,571,572,573,574,575,576,577,578,579,580,581,528]
  | 7 => [63,64,65,66,67,68,69,70,71,570,563,564,565,566,567,568,569,571,572,573,574,575,576,577,578,579,580,581,529]
  | 8 => [72,73,74,75,76,77,78,79,80,571,563,564,565,566,567,568,569,570,572,573,574,575,576,577,578,579,580,581,545]
  | 9 => [81,82,83,84,85,86,87,88,89,572,563,564,565,566,567,568,569,570,571,573,574,575,576,577,578,579,580,581,546]
  | 10 => [90,91,92,93,94,95,96,97,98,573,563,564,565,566,567,568,569,570,571,572,574,575,576,577,578,579,580,581,547]
  | 11 => [99,100,101,102,103,104,105,106,107,574,563,564,565,566,567,568,569,570,571,572,573,575,576,577,578,579,580,581,548]
  | 12 => [108,109,110,111,112,113,114,115,116,575,563,564,565,566,567,568,569,570,571,572,573,574,576,577,578,579,580,581,549]
  | 13 => [117,118,119,120,121,122,123,124,125,576,563,564,565,566,567,568,569,570,571,572,573,574,575,577,578,579,580,581,550]
  | 14 => [204,205,206,207,208,209,210,211,212,577,563,564,565,566,567,568,569,570,571,572,573,574,575,576,537,530,531,532,533]
  | 15 => [213,214,215,216,217,218,219,220,221,578,563,564,565,566,567,568,569,570,571,572,573,574,575,576,538,530,531,532,533]
  | 16 => [222,223,224,225,226,227,228,229,230,579,563,564,565,566,567,568,569,570,571,572,573,574,575,576,539,530,531,532,533]
  | 17 => [231,232,233,234,235,236,237,238,239,580,563,564,565,566,567,568,569,570,571,572,573,574,575,576,540,530,531,532,533]
  | 18 => [240,241,242,243,244,245,246,247,248,581,563,564,565,566,567,568,569,570,571,572,573,574,575,576,541,530,531,532,533]
  | 19 => [249,250,251,252,253,254,255,256,257,582,563,564,565,566,567,568,569,570,571,572,573,574,575,576,542,530,531,532,533]
  | 20 => [258,259,260,261,262,263,264,265,266,583,563,564,565,566,567,568,569,570,571,572,573,574,575,576,543,530,531,532,533]
  | 21 => [267,268,269,270,271,272,273,274,275,584,563,564,565,566,567,568,569,570,571,572,573,574,575,576,544,530,531,532,533]
  | 22 => [276,277,278,279,280,281,282,283,284,285,286,287,585,563,564,565,566,567,568,569,570,571,572,573,574,575,576,554,553]
  | 23 => [288,289,290,291,292,293,294,295,296,297,298,299,300,586,563,564,565,566,567,568,569,570,571,572,573,574,575,576,516]
  | 24 => [301,302,303,304,305,306,307,308,309,310,311,312,313,587,563,564,565,566,567,568,569,570,571,572,573,574,575,576,517]
  | 25 => [314,315,316,317,318,319,320,321,322,323,324,325,326,588,563,564,565,566,567,568,569,570,571,572,573,574,575,576,518]
  | 26 => [327,328,329,330,331,332,333,334,335,336,337,338,339,589,563,564,565,566,567,568,569,570,571,572,573,574,575,576,519]
  | 27 => [340,341,342,343,344,345,346,347,348,349,350,351,352,590,563,564,565,566,567,568,569,570,571,572,573,574,575,576,520]
  | 28 => [353,354,355,356,357,358,359,360,361,362,363,364,365,591,563,564,565,566,567,568,569,570,571,572,573,574,575,576,521]
  | 29 => [422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,603,592,593,594,595,596,597,598,599,530,531,532,533,534]
  | 30 => [437,438,439,440,441,442,443,444,445,446,447,448,449,450,451,604,592,593,594,595,596,597,598,599,531,530,532,533,534]
  | 31 => [452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,605,592,593,594,595,596,597,598,599,532,530,531,533,534]
  | 32 => [467,468,469,470,471,472,473,474,475,476,477,478,479,480,481,606,592,593,594,595,596,597,598,599,533,530,531,532,534]
  | 33 => [482,483,484,485,486,487,488,489,490,491,492,493,494,495,496,607,592,593,594,595,596,597,598,599,534,530,531,532,533]
  | _ => []


abbrev frameR14 : MidFrames 76 mass := catalogFrames massFits massOverlap (14 : Fin 17)

private theorem unitOK (i : Fin 34) : UnitListOK 798 (start 14) (mass 14) 29 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR14 : UnitBlock (I:=Fin 34) (b:=76) (lab roster (14 : Fin 17)) :=
  listedUnitBlock (lab roster 14) (label_readback 14) unitLabel unitOK

def donor (i : Fin 19) : Fin 17 :=
  ⟨owner i % 17,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 19) :
    CatalogBankOK (r:=798) (b:=76) (M:=mass) (next:=next) (donor i) (14 : Fin 17) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 798 76 (mass (donor i)) (mass (next (donor i))) 47
    (mass (donor i)-(76-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 19) : (spec i).receiverStart = start 14 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 19) : next (donor i) ≠ 14 := by
  fin_cases i <;> decide +kernel

def catalogBankR14 (i : Fin 19) : CatalogBank roster next frameR14 (14 : Fin 17) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 14) (label_readback 14) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR14 : CatalogMiddle roster next frameR14 (14 : Fin 17) (Fin 34) (Fin 19) (Fin 53) where
  unit := unitBlockR14
  bank := catalogBankR14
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

private theorem maskPaint (i : Fin 19) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 14 := by
  fin_cases i <;> decide +kernel

def maskR14 (i : Fin 19) : CatalogMaskTrace (middleR14.bank i) coreWidth tailWidth ink where
  room := massOverlap (donor i) (next (donor i))
  fit := tailFit (donor i)
  cutoff := bankCutoff i
  frame_eq := rfl
  tail_cap := tailBound (donor i)
  donor_eq := catalog_frozen_donor roster (bankOKActual i) _ (label_readback (donor i)) (bankDonorStart i)
  successor_eq := catalog_frozen_successor roster (bankOKActual i) _ (label_readback (next (donor i)))
    (bankSuccessorStart i)
  tailIndex := ⟨maskedTailNat i,tailIndexFits i⟩
  survives := catalog_survivors_ge (middleR14.bank i) _ (survivalCheck i)
  paints := Fin.ext (maskPaint i)

private theorem mask_ordered_eval_check (i : Fin 19) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 53) (i : Fin 19) (h : middleR14.decode s = .inr i)
    (k : Fin (middleR14.bank i).spec.survivors.length) :
    (thirdData.labels s)[((middleR14.bank i).order (.inl (.inr k))).val]! =
      start (middleR14.bank i).donor + coreWidth (middleR14.bank i).donor
        + (maskR14 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (thirdLabels s)[((middleR14.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR14.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR14
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R14
