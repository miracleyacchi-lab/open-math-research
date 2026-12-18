import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import PilotA17B76C147R13Bank
import PairedInputA17B76C147RawR13
import SplitR2UnitMiddle171

namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R13
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R13
noncomputable section

def unitSeat (i : Fin 36) : Fin 53 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,39,40,41,42,43,44,45] : Array (Fin 53))[i.val]!
def bankSeat (i : Fin 17) : Fin 53 := (#[14,15,16,17,18,19,20,21,22,38,46,47,48,49,50,51,52] : Array (Fin 53))[i.val]!
def maskedTailNat (i : Fin 17) : ℕ := (#[0,1,2,3,4,5,6,7,9,17,16,9,10,11,13,14,15] : Array ℕ)[i.val]!
def middleDecode (s : Fin 53) : Fin 36 ⊕ Fin 17 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inr 9,.inl 29,.inl 30,.inl 31,.inl 32,.inl 33,.inl 34,.inl 35,.inr 10,.inr 11,.inr 12,.inr 13,.inr 14,.inr 15,.inr 16] : Array (Fin 36 ⊕ Fin 17))[s.val]!

theorem seat_readback (s : Fin 53) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 36) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,516,517,518,519,520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,476]
  | 1 => [9,10,11,12,13,14,15,16,17,517,516,518,519,520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,477]
  | 2 => [18,19,20,21,22,23,24,25,26,518,516,517,519,520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,478]
  | 3 => [27,28,29,30,31,32,33,34,35,519,516,517,518,520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,479]
  | 4 => [36,37,38,39,40,41,42,43,44,520,516,517,518,519,521,522,523,524,525,526,527,528,529,530,531,532,533,534,480]
  | 5 => [45,46,47,48,49,50,51,52,53,521,516,517,518,519,520,522,523,524,525,526,527,528,529,530,531,532,533,534,481]
  | 6 => [54,55,56,57,58,59,60,61,62,522,516,517,518,519,520,521,523,524,525,526,527,528,529,530,531,532,533,534,482]
  | 7 => [63,64,65,66,67,68,69,70,71,523,516,517,518,519,520,521,522,524,525,526,527,528,529,530,531,532,533,534,498]
  | 8 => [72,73,74,75,76,77,78,79,80,524,516,517,518,519,520,521,522,523,525,526,527,528,529,530,531,532,533,534,499]
  | 9 => [81,82,83,84,85,86,87,88,89,525,516,517,518,519,520,521,522,523,524,526,527,528,529,530,531,532,533,534,500]
  | 10 => [90,91,92,93,94,95,96,97,98,526,516,517,518,519,520,521,522,523,524,525,527,528,529,530,531,532,533,534,501]
  | 11 => [99,100,101,102,103,104,105,106,107,527,516,517,518,519,520,521,522,523,524,525,526,528,529,530,531,532,533,534,502]
  | 12 => [108,109,110,111,112,113,114,115,116,528,516,517,518,519,520,521,522,523,524,525,526,527,529,530,531,532,533,534,503]
  | 13 => [117,118,119,120,121,122,123,124,125,529,516,517,518,519,520,521,522,523,524,525,526,527,528,530,531,532,533,534,504]
  | 14 => [214,215,216,217,218,219,220,221,222,530,516,517,518,519,520,521,522,523,524,525,526,527,528,529,490,483,484,485,486]
  | 15 => [223,224,225,226,227,228,229,230,231,531,516,517,518,519,520,521,522,523,524,525,526,527,528,529,491,483,484,485,486]
  | 16 => [232,233,234,235,236,237,238,239,240,532,516,517,518,519,520,521,522,523,524,525,526,527,528,529,492,483,484,485,486]
  | 17 => [241,242,243,244,245,246,247,248,249,533,516,517,518,519,520,521,522,523,524,525,526,527,528,529,493,483,484,485,486]
  | 18 => [250,251,252,253,254,255,256,257,258,534,516,517,518,519,520,521,522,523,524,525,526,527,528,529,494,483,484,485,486]
  | 19 => [259,260,261,262,263,264,265,266,267,535,516,517,518,519,520,521,522,523,524,525,526,527,528,529,495,483,484,485,486]
  | 20 => [268,269,270,271,272,273,274,275,276,536,516,517,518,519,520,521,522,523,524,525,526,527,528,529,496,483,484,485,486]
  | 21 => [277,278,279,280,281,282,283,284,285,537,516,517,518,519,520,521,522,523,524,525,526,527,528,529,497,483,484,485,486]
  | 22 => [286,287,288,289,290,291,292,293,294,295,538,516,517,518,519,520,521,522,523,524,525,526,527,528,529,510,507,508,509]
  | 23 => [296,297,298,299,300,301,302,303,304,305,306,307,308,539,516,517,518,519,520,521,522,523,524,525,526,527,528,529,469]
  | 24 => [309,310,311,312,313,314,315,316,317,318,319,320,321,540,516,517,518,519,520,521,522,523,524,525,526,527,528,529,470]
  | 25 => [322,323,324,325,326,327,328,329,330,331,332,333,334,541,516,517,518,519,520,521,522,523,524,525,526,527,528,529,471]
  | 26 => [335,336,337,338,339,340,341,342,343,344,345,346,347,542,516,517,518,519,520,521,522,523,524,525,526,527,528,529,472]
  | 27 => [348,349,350,351,352,353,354,355,356,357,358,359,360,543,516,517,518,519,520,521,522,523,524,525,526,527,528,529,473]
  | 28 => [361,362,363,364,365,366,367,368,369,370,371,372,373,544,516,517,518,519,520,521,522,523,524,525,526,527,528,529,474]
  | 29 => [384,385,386,387,388,389,390,391,392,393,394,395,396,397,556,545,546,547,548,549,550,551,552,554,483,484,485,486,487]
  | 30 => [398,399,400,401,402,403,404,405,406,407,408,409,410,411,557,545,546,547,548,549,550,551,552,554,484,483,485,486,487]
  | 31 => [412,413,414,415,416,417,418,419,420,421,422,423,424,425,558,545,546,547,548,549,550,551,552,554,485,483,484,486,487]
  | 32 => [426,427,428,429,430,431,432,433,434,435,436,437,438,439,559,545,546,547,548,549,550,551,552,554,486,483,484,485,487]
  | 33 => [440,441,442,443,444,445,446,447,448,449,450,451,452,453,560,545,546,547,548,549,550,551,552,554,487,483,484,485,486]
  | 34 => [454,455,456,457,458,459,460,461,462,463,464,465,466,467,561,545,546,547,548,549,550,551,552,554,488,483,484,485,486]
  | 35 => [468,657,658,659,660,661,662,663,664,665,666,667,668,669,562,545,546,547,548,549,550,551,552,554,489,483,484,485,486]
  | _ => []


abbrev frameR13 : MidFrames 76 mass := catalogFrames massFits massOverlap (13 : Fin 17)

private theorem unitOK (i : Fin 36) : UnitListOK 798 (start 13) (mass 13) 29 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR13 : UnitBlock (I:=Fin 36) (b:=76) (lab roster (13 : Fin 17)) :=
  listedUnitBlock (lab roster 13) (label_readback 13) unitLabel unitOK

def donor (i : Fin 17) : Fin 17 :=
  ⟨owner i % 17,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 17) :
    CatalogBankOK (r:=798) (b:=76) (M:=mass) (next:=next) (donor i) (13 : Fin 17) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 798 76 (mass (donor i)) (mass (next (donor i))) 47
    (mass (donor i)-(76-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 17) : (spec i).receiverStart = start 13 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 17) : next (donor i) ≠ 13 := by
  fin_cases i <;> decide +kernel

def catalogBankR13 (i : Fin 17) : CatalogBank roster next frameR13 (13 : Fin 17) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 13) (label_readback 13) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR13 : CatalogMiddle roster next frameR13 (13 : Fin 17) (Fin 36) (Fin 17) (Fin 53) where
  unit := unitBlockR13
  bank := catalogBankR13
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

private theorem maskPaint (i : Fin 17) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 13 := by
  fin_cases i <;> decide +kernel

def maskR13 (i : Fin 17) : CatalogMaskTrace (middleR13.bank i) coreWidth tailWidth ink where
  room := massOverlap (donor i) (next (donor i))
  fit := tailFit (donor i)
  cutoff := bankCutoff i
  frame_eq := rfl
  tail_cap := tailBound (donor i)
  donor_eq := catalog_frozen_donor roster (bankOKActual i) _ (label_readback (donor i)) (bankDonorStart i)
  successor_eq := catalog_frozen_successor roster (bankOKActual i) _ (label_readback (next (donor i)))
    (bankSuccessorStart i)
  tailIndex := ⟨maskedTailNat i,tailIndexFits i⟩
  survives := catalog_survivors_ge (middleR13.bank i) _ (survivalCheck i)
  paints := Fin.ext (maskPaint i)

private theorem mask_ordered_eval_check (i : Fin 17) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 53) (i : Fin 17) (h : middleR13.decode s = .inr i)
    (k : Fin (middleR13.bank i).spec.survivors.length) :
    (thirdData.labels s)[((middleR13.bank i).order (.inl (.inr k))).val]! =
      start (middleR13.bank i).donor + coreWidth (middleR13.bank i).donor
        + (maskR13 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (thirdLabels s)[((middleR13.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR13.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR13
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R13
