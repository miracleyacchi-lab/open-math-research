import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import PilotA17B76C147R11Bank
import PairedInputA17B76C147RawR11
import SplitR2UnitMiddle171

namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R11
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R11
noncomputable section

def unitSeat (i : Fin 34) : Fin 53 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,24,25,26,27,28,29,30,31,32,33,34,35,36,37,40,43,44,45,46] : Array (Fin 53))[i.val]!
def bankSeat (i : Fin 19) : Fin 53 := (#[15,16,17,18,19,20,21,22,23,38,39,41,42,47,48,49,50,51,52] : Array (Fin 53))[i.val]!
def maskedTailNat (i : Fin 19) : ℕ := (#[0,1,2,3,4,5,6,7,8,15,17,15,17,9,10,11,12,13,14] : Array ℕ)[i.val]!
def middleDecode (s : Fin 53) : Fin 34 ⊕ Fin 19 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inr 9,.inr 10,.inl 29,.inr 11,.inr 12,.inl 30,.inl 31,.inl 32,.inl 33,.inr 13,.inr 14,.inr 15,.inr 16,.inr 17,.inr 18] : Array (Fin 34 ⊕ Fin 19))[s.val]!

theorem seat_readback (s : Fin 53) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 34) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,437,438,439,440,382]
  | 1 => [9,10,11,12,13,14,15,16,17,423,422,424,425,426,427,428,429,430,431,432,433,434,435,436,437,438,439,440,383]
  | 2 => [18,19,20,21,22,23,24,25,26,424,422,423,425,426,427,428,429,430,431,432,433,434,435,436,437,438,439,440,384]
  | 3 => [27,28,29,30,31,32,33,34,35,425,422,423,424,426,427,428,429,430,431,432,433,434,435,436,437,438,439,440,385]
  | 4 => [36,37,38,39,40,41,42,43,44,426,422,423,424,425,427,428,429,430,431,432,433,434,435,436,437,438,439,440,386]
  | 5 => [45,46,47,48,49,50,51,52,53,427,422,423,424,425,426,428,429,430,431,432,433,434,435,436,437,438,439,440,387]
  | 6 => [54,55,56,57,58,59,60,61,62,428,422,423,424,425,426,427,429,430,431,432,433,434,435,436,437,438,439,440,388]
  | 7 => [63,64,65,66,67,68,69,70,71,429,422,423,424,425,426,427,428,430,431,432,433,434,435,436,437,438,439,440,389]
  | 8 => [72,73,74,75,76,77,78,79,80,430,422,423,424,425,426,427,428,429,431,432,433,434,435,436,437,438,439,440,390]
  | 9 => [81,82,83,84,85,86,87,88,89,431,422,423,424,425,426,427,428,429,430,432,433,434,435,436,437,438,439,440,404]
  | 10 => [90,91,92,93,94,95,96,97,98,432,422,423,424,425,426,427,428,429,430,431,433,434,435,436,437,438,439,440,405]
  | 11 => [99,100,101,102,103,104,105,106,107,433,422,423,424,425,426,427,428,429,430,431,432,434,435,436,437,438,439,440,406]
  | 12 => [108,109,110,111,112,113,114,115,116,434,422,423,424,425,426,427,428,429,430,431,432,433,435,436,437,438,439,440,407]
  | 13 => [117,118,119,120,121,122,123,124,125,435,422,423,424,425,426,427,428,429,430,431,432,433,434,436,437,438,439,440,408]
  | 14 => [126,127,128,129,130,131,132,133,134,436,422,423,424,425,426,427,428,429,430,431,432,433,434,435,437,438,439,440,409]
  | 15 => [222,223,224,225,226,227,228,229,230,231,437,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,397,391,392]
  | 16 => [232,233,234,235,236,237,238,239,240,241,438,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,398,391,392]
  | 17 => [242,243,244,245,246,247,248,249,250,251,439,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,399,391,392]
  | 18 => [252,253,254,255,256,257,258,259,260,261,440,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,400,391,392]
  | 19 => [262,263,264,265,266,267,268,269,270,271,441,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,401,391,392]
  | 20 => [272,273,274,275,276,277,278,279,280,281,442,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,402,391,392]
  | 21 => [282,283,284,285,286,287,288,289,290,291,443,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,403,391,392]
  | 22 => [292,293,294,295,296,297,298,299,300,301,302,303,444,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,375]
  | 23 => [304,305,306,307,308,309,310,311,312,313,314,315,445,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,376]
  | 24 => [316,317,318,319,320,321,322,323,324,325,326,327,446,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,377]
  | 25 => [328,329,330,331,332,333,334,335,336,337,338,339,447,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,378]
  | 26 => [340,341,342,343,344,345,346,347,348,349,350,351,448,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,379]
  | 27 => [352,353,354,355,356,357,358,359,360,361,362,363,449,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,380]
  | 28 => [364,365,366,367,368,369,370,371,372,373,374,563,450,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,381]
  | 29 => [591,592,593,594,595,596,597,598,599,600,601,602,603,604,605,467,451,452,453,454,455,456,457,458,459,466,394,391,392]
  | 30 => [625,626,627,628,629,630,631,632,633,634,635,462,451,452,453,454,455,456,457,458,459,420,413,414,415,416,417,418,419]
  | 31 => [636,637,638,639,640,641,642,643,644,645,646,647,648,649,650,651,463,451,452,453,454,455,456,457,458,459,391,392,393]
  | 32 => [652,653,654,655,656,657,658,659,660,661,662,663,664,665,666,667,464,451,452,453,454,455,456,457,458,459,392,391,393]
  | 33 => [668,669,670,671,672,673,674,675,676,677,678,679,680,681,682,683,465,451,452,453,454,455,456,457,458,459,393,391,392]
  | _ => []


abbrev frameR11 : MidFrames 76 mass := catalogFrames massFits massOverlap (11 : Fin 17)

private theorem unitOK (i : Fin 34) : UnitListOK 798 (start 11) (mass 11) 29 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR11 : UnitBlock (I:=Fin 34) (b:=76) (lab roster (11 : Fin 17)) :=
  listedUnitBlock (lab roster 11) (label_readback 11) unitLabel unitOK

def donor (i : Fin 19) : Fin 17 :=
  ⟨owner i % 17,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 19) :
    CatalogBankOK (r:=798) (b:=76) (M:=mass) (next:=next) (donor i) (11 : Fin 17) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 798 76 (mass (donor i)) (mass (next (donor i))) 47
    (mass (donor i)-(76-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 19) : (spec i).receiverStart = start 11 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 19) : next (donor i) ≠ 11 := by
  fin_cases i <;> decide +kernel

def catalogBankR11 (i : Fin 19) : CatalogBank roster next frameR11 (11 : Fin 17) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 11) (label_readback 11) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR11 : CatalogMiddle roster next frameR11 (11 : Fin 17) (Fin 34) (Fin 19) (Fin 53) where
  unit := unitBlockR11
  bank := catalogBankR11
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

private theorem maskPaint (i : Fin 19) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 11 := by
  fin_cases i <;> decide +kernel

def maskR11 (i : Fin 19) : CatalogMaskTrace (middleR11.bank i) coreWidth tailWidth ink where
  room := massOverlap (donor i) (next (donor i))
  fit := tailFit (donor i)
  cutoff := bankCutoff i
  frame_eq := rfl
  tail_cap := tailBound (donor i)
  donor_eq := catalog_frozen_donor roster (bankOKActual i) _ (label_readback (donor i)) (bankDonorStart i)
  successor_eq := catalog_frozen_successor roster (bankOKActual i) _ (label_readback (next (donor i)))
    (bankSuccessorStart i)
  tailIndex := ⟨maskedTailNat i,tailIndexFits i⟩
  survives := catalog_survivors_ge (middleR11.bank i) _ (survivalCheck i)
  paints := Fin.ext (maskPaint i)

private theorem mask_ordered_eval_check (i : Fin 19) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 53) (i : Fin 19) (h : middleR11.decode s = .inr i)
    (k : Fin (middleR11.bank i).spec.survivors.length) :
    (thirdData.labels s)[((middleR11.bank i).order (.inl (.inr k))).val]! =
      start (middleR11.bank i).donor + coreWidth (middleR11.bank i).donor
        + (maskR11 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (thirdLabels s)[((middleR11.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR11.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR11
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R11
