import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import PilotA17B76C147R9Bank
import PairedInputA17B76C147RawR9
import SplitR2UnitMiddle171

namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R9
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R9
noncomputable section

def unitSeat (i : Fin 34) : Fin 53 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,26,27,28,29,30,31,32,33,34,35,36,37,38,39,42,43,44,45,46] : Array (Fin 53))[i.val]!
def bankSeat (i : Fin 19) : Fin 53 := (#[15,16,17,18,19,20,21,22,23,24,25,40,41,47,48,49,50,51,52] : Array (Fin 53))[i.val]!
def maskedTailNat (i : Fin 19) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,10,16,17,10,11,12,13,14,15] : Array ℕ)[i.val]!
def middleDecode (s : Fin 53) : Fin 34 ⊕ Fin 19 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inr 9,.inr 10,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inr 11,.inr 12,.inl 29,.inl 30,.inl 31,.inl 32,.inl 33,.inr 13,.inr 14,.inr 15,.inr 16,.inr 17,.inr 18] : Array (Fin 34 ⊕ Fin 19))[s.val]!

theorem seat_readback (s : Fin 53) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 34) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,287]
  | 1 => [9,10,11,12,13,14,15,16,17,329,328,330,331,332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,288]
  | 2 => [18,19,20,21,22,23,24,25,26,330,328,329,331,332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,289]
  | 3 => [27,28,29,30,31,32,33,34,35,331,328,329,330,332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,290]
  | 4 => [36,37,38,39,40,41,42,43,44,332,328,329,330,331,333,334,335,336,337,338,339,340,341,342,343,344,345,346,291]
  | 5 => [45,46,47,48,49,50,51,52,53,333,328,329,330,331,332,334,335,336,337,338,339,340,341,342,343,344,345,346,292]
  | 6 => [54,55,56,57,58,59,60,61,62,334,328,329,330,331,332,333,335,336,337,338,339,340,341,342,343,344,345,346,293]
  | 7 => [63,64,65,66,67,68,69,70,71,335,328,329,330,331,332,333,334,336,337,338,339,340,341,342,343,344,345,346,294]
  | 8 => [72,73,74,75,76,77,78,79,80,336,328,329,330,331,332,333,334,335,337,338,339,340,341,342,343,344,345,346,295]
  | 9 => [81,82,83,84,85,86,87,88,89,337,328,329,330,331,332,333,334,335,336,338,339,340,341,342,343,344,345,346,296]
  | 10 => [90,91,92,93,94,95,96,97,98,338,328,329,330,331,332,333,334,335,336,337,339,340,341,342,343,344,345,346,310]
  | 11 => [99,100,101,102,103,104,105,106,107,339,328,329,330,331,332,333,334,335,336,337,338,340,341,342,343,344,345,346,311]
  | 12 => [108,109,110,111,112,113,114,115,116,340,328,329,330,331,332,333,334,335,336,337,338,339,341,342,343,344,345,346,312]
  | 13 => [117,118,119,120,121,122,123,124,125,341,328,329,330,331,332,333,334,335,336,337,338,339,340,342,343,344,345,346,313]
  | 14 => [126,127,128,129,130,131,132,133,134,342,328,329,330,331,332,333,334,335,336,337,338,339,340,341,343,344,345,346,314]
  | 15 => [240,241,242,243,244,245,246,247,248,249,250,343,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,302,297]
  | 16 => [251,252,253,254,255,256,257,258,259,260,261,344,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,303,297]
  | 17 => [262,263,264,265,266,267,268,269,270,271,272,345,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,304,297]
  | 18 => [273,274,275,276,277,278,279,280,469,470,471,346,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,305,297]
  | 19 => [472,473,474,475,476,477,478,479,480,481,482,347,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,306,297]
  | 20 => [483,484,485,486,487,488,489,490,491,492,493,348,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,307,297]
  | 21 => [494,495,496,497,498,499,500,501,502,503,504,349,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,308,297]
  | 22 => [505,506,507,508,509,510,511,512,513,514,515,350,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,309,297]
  | 23 => [516,517,518,519,520,521,522,523,524,525,526,527,351,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,281]
  | 24 => [528,529,530,531,532,533,534,535,536,537,538,539,352,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,282]
  | 25 => [540,541,542,543,544,545,546,547,548,549,550,551,353,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,283]
  | 26 => [552,553,554,555,556,557,558,559,560,561,562,563,354,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,284]
  | 27 => [564,565,566,567,568,569,570,571,572,573,574,575,355,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,285]
  | 28 => [576,577,578,579,580,581,582,583,584,585,586,587,356,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,286]
  | 29 => [604,605,606,607,608,609,610,611,612,613,614,615,616,617,370,357,358,359,360,361,362,363,364,365,366,367,297,298,299]
  | 30 => [618,619,620,621,622,623,624,625,626,627,628,629,630,631,632,371,357,358,359,360,361,362,363,364,365,366,367,298,297]
  | 31 => [633,634,635,636,637,638,639,640,641,642,643,644,645,646,647,372,357,358,359,360,361,362,363,364,365,366,367,299,297]
  | 32 => [648,649,650,651,652,653,654,655,656,657,658,659,660,661,662,373,357,358,359,360,361,362,363,364,365,366,367,300,297]
  | 33 => [663,664,665,666,667,668,669,670,671,672,673,674,675,676,677,374,357,358,359,360,361,362,363,364,365,366,367,301,297]
  | _ => []


abbrev frameR9 : MidFrames 76 mass := catalogFrames massFits massOverlap (9 : Fin 17)

private theorem unitOK (i : Fin 34) : UnitListOK 798 (start 9) (mass 9) 29 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR9 : UnitBlock (I:=Fin 34) (b:=76) (lab roster (9 : Fin 17)) :=
  listedUnitBlock (lab roster 9) (label_readback 9) unitLabel unitOK

def donor (i : Fin 19) : Fin 17 :=
  ⟨owner i % 17,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 19) :
    CatalogBankOK (r:=798) (b:=76) (M:=mass) (next:=next) (donor i) (9 : Fin 17) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 798 76 (mass (donor i)) (mass (next (donor i))) 47
    (mass (donor i)-(76-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 19) : (spec i).receiverStart = start 9 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 19) : next (donor i) ≠ 9 := by
  fin_cases i <;> decide +kernel

def catalogBankR9 (i : Fin 19) : CatalogBank roster next frameR9 (9 : Fin 17) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 9) (label_readback 9) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR9 : CatalogMiddle roster next frameR9 (9 : Fin 17) (Fin 34) (Fin 19) (Fin 53) where
  unit := unitBlockR9
  bank := catalogBankR9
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

private theorem maskPaint (i : Fin 19) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 9 := by
  fin_cases i <;> decide +kernel

def maskR9 (i : Fin 19) : CatalogMaskTrace (middleR9.bank i) coreWidth tailWidth ink where
  room := massOverlap (donor i) (next (donor i))
  fit := tailFit (donor i)
  cutoff := bankCutoff i
  frame_eq := rfl
  tail_cap := tailBound (donor i)
  donor_eq := catalog_frozen_donor roster (bankOKActual i) _ (label_readback (donor i)) (bankDonorStart i)
  successor_eq := catalog_frozen_successor roster (bankOKActual i) _ (label_readback (next (donor i)))
    (bankSuccessorStart i)
  tailIndex := ⟨maskedTailNat i,tailIndexFits i⟩
  survives := catalog_survivors_ge (middleR9.bank i) _ (survivalCheck i)
  paints := Fin.ext (maskPaint i)

private theorem mask_ordered_eval_check (i : Fin 19) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 53) (i : Fin 19) (h : middleR9.decode s = .inr i)
    (k : Fin (middleR9.bank i).spec.survivors.length) :
    (thirdData.labels s)[((middleR9.bank i).order (.inl (.inr k))).val]! =
      start (middleR9.bank i).donor + coreWidth (middleR9.bank i).donor
        + (maskR9 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (thirdLabels s)[((middleR9.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR9.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR9
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R9
