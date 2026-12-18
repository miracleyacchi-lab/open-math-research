import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import PilotA17B76C147R7Bank
import PairedInputA17B76C147RawR7
import SplitR2UnitMiddle171

namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R7
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R7
noncomputable section

def unitSeat (i : Fin 34) : Fin 53 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,27,28,29,30,31,32,33,34,35,36,37,38,39,42,43,44,45,46] : Array (Fin 53))[i.val]!
def bankSeat (i : Fin 19) : Fin 53 := (#[16,17,18,19,20,21,22,23,24,25,26,40,41,47,48,49,50,51,52] : Array (Fin 53))[i.val]!
def maskedTailNat (i : Fin 19) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,10,13,17,11,12,14,15,16,17] : Array ℕ)[i.val]!
def middleDecode (s : Fin 53) : Fin 34 ⊕ Fin 19 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inl 15,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inr 9,.inr 10,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inr 11,.inr 12,.inl 29,.inl 30,.inl 31,.inl 32,.inl 33,.inr 13,.inr 14,.inr 15,.inr 16,.inr 17,.inr 18] : Array (Fin 34 ⊕ Fin 19))[s.val]!

theorem seat_readback (s : Fin 53) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 34) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,194]
  | 1 => [9,10,11,12,13,14,15,16,17,235,234,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,195]
  | 2 => [18,19,20,21,22,23,24,25,26,236,234,235,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,196]
  | 3 => [27,28,29,30,31,32,33,34,35,237,234,235,236,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,197]
  | 4 => [36,37,38,39,40,41,42,43,44,238,234,235,236,237,239,240,241,242,243,244,245,246,247,248,249,250,251,252,198]
  | 5 => [45,46,47,48,49,50,51,52,53,239,234,235,236,237,238,240,241,242,243,244,245,246,247,248,249,250,251,252,199]
  | 6 => [54,55,56,57,58,59,60,61,62,240,234,235,236,237,238,239,241,242,243,244,245,246,247,248,249,250,251,252,200]
  | 7 => [63,64,65,66,67,68,69,70,71,241,234,235,236,237,238,239,240,242,243,244,245,246,247,248,249,250,251,252,201]
  | 8 => [72,73,74,75,76,77,78,79,80,242,234,235,236,237,238,239,240,241,243,244,245,246,247,248,249,250,251,252,202]
  | 9 => [81,82,83,84,85,86,87,88,89,243,234,235,236,237,238,239,240,241,242,244,245,246,247,248,249,250,251,252,203]
  | 10 => [90,91,92,93,94,95,96,97,98,244,234,235,236,237,238,239,240,241,242,243,245,246,247,248,249,250,251,252,216]
  | 11 => [99,100,101,102,103,104,105,106,107,245,234,235,236,237,238,239,240,241,242,243,244,246,247,248,249,250,251,252,217]
  | 12 => [108,109,110,111,112,113,114,115,116,246,234,235,236,237,238,239,240,241,242,243,244,245,247,248,249,250,251,252,218]
  | 13 => [117,118,119,120,121,122,123,124,125,247,234,235,236,237,238,239,240,241,242,243,244,245,246,248,249,250,251,252,219]
  | 14 => [126,127,128,129,130,131,132,133,134,248,234,235,236,237,238,239,240,241,242,243,244,245,246,247,249,250,251,252,220]
  | 15 => [135,136,137,138,139,140,141,142,143,249,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,250,251,252,221]
  | 16 => [437,438,439,440,441,442,443,444,445,446,250,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,209,204]
  | 17 => [447,448,449,450,451,452,453,454,455,456,251,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,210,204]
  | 18 => [457,458,459,460,461,462,463,464,465,466,252,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,211,204]
  | 19 => [467,468,469,470,471,472,473,474,475,476,253,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,212,204]
  | 20 => [477,478,479,480,481,482,483,484,485,486,254,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,213,204]
  | 21 => [487,488,489,490,491,492,493,494,495,496,255,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,214,204]
  | 22 => [497,498,499,500,501,502,503,504,505,506,256,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,215,204]
  | 23 => [507,508,509,510,511,512,513,514,515,516,517,257,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,187]
  | 24 => [518,519,520,521,522,523,524,525,526,527,528,258,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,188]
  | 25 => [529,530,531,532,533,534,535,536,537,538,539,259,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,189]
  | 26 => [540,541,542,543,544,545,546,547,548,549,550,260,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,190]
  | 27 => [551,552,553,554,555,556,557,558,559,560,561,261,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,191]
  | 28 => [562,563,564,565,566,567,568,569,570,571,572,262,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,192]
  | 29 => [597,598,599,600,601,602,603,604,605,606,607,608,609,610,277,263,264,265,266,267,268,269,270,271,272,273,276,205,204]
  | 30 => [611,612,613,614,615,616,617,618,619,620,621,622,623,624,278,263,264,265,266,267,268,269,270,271,272,273,276,206,204]
  | 31 => [625,626,627,628,629,630,631,632,633,634,635,636,637,638,279,263,264,265,266,267,268,269,270,271,272,273,276,207,204]
  | 32 => [639,640,641,642,643,644,645,646,647,648,649,650,651,652,274,263,264,265,266,267,268,269,270,271,272,273,229,227,228]
  | 33 => [653,654,655,656,657,658,659,660,661,662,663,664,665,666,667,275,263,264,265,266,267,268,269,270,271,272,273,204,205]
  | _ => []


abbrev frameR7 : MidFrames 76 mass := catalogFrames massFits massOverlap (7 : Fin 17)

private theorem unitOK (i : Fin 34) : UnitListOK 798 (start 7) (mass 7) 29 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR7 : UnitBlock (I:=Fin 34) (b:=76) (lab roster (7 : Fin 17)) :=
  listedUnitBlock (lab roster 7) (label_readback 7) unitLabel unitOK

def donor (i : Fin 19) : Fin 17 :=
  ⟨owner i % 17,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 19) :
    CatalogBankOK (r:=798) (b:=76) (M:=mass) (next:=next) (donor i) (7 : Fin 17) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 798 76 (mass (donor i)) (mass (next (donor i))) 47
    (mass (donor i)-(76-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 19) : (spec i).receiverStart = start 7 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 19) : next (donor i) ≠ 7 := by
  fin_cases i <;> decide +kernel

def catalogBankR7 (i : Fin 19) : CatalogBank roster next frameR7 (7 : Fin 17) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 7) (label_readback 7) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR7 : CatalogMiddle roster next frameR7 (7 : Fin 17) (Fin 34) (Fin 19) (Fin 53) where
  unit := unitBlockR7
  bank := catalogBankR7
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

private theorem maskPaint (i : Fin 19) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 7 := by
  fin_cases i <;> decide +kernel

def maskR7 (i : Fin 19) : CatalogMaskTrace (middleR7.bank i) coreWidth tailWidth ink where
  room := massOverlap (donor i) (next (donor i))
  fit := tailFit (donor i)
  cutoff := bankCutoff i
  frame_eq := rfl
  tail_cap := tailBound (donor i)
  donor_eq := catalog_frozen_donor roster (bankOKActual i) _ (label_readback (donor i)) (bankDonorStart i)
  successor_eq := catalog_frozen_successor roster (bankOKActual i) _ (label_readback (next (donor i)))
    (bankSuccessorStart i)
  tailIndex := ⟨maskedTailNat i,tailIndexFits i⟩
  survives := catalog_survivors_ge (middleR7.bank i) _ (survivalCheck i)
  paints := Fin.ext (maskPaint i)

private theorem mask_ordered_eval_check (i : Fin 19) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 53) (i : Fin 19) (h : middleR7.decode s = .inr i)
    (k : Fin (middleR7.bank i).spec.survivors.length) :
    (thirdData.labels s)[((middleR7.bank i).order (.inl (.inr k))).val]! =
      start (middleR7.bank i).donor + coreWidth (middleR7.bank i).donor
        + (maskR7 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (thirdLabels s)[((middleR7.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR7.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR7
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R7
