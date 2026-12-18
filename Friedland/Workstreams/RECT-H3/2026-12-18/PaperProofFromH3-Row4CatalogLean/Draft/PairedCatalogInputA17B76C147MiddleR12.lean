import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import PilotA17B76C147R12Bank
import PairedInputA17B76C147RawR12
import SplitR2UnitMiddle171

namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R12
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R12
noncomputable section

def unitSeat (i : Fin 36) : Fin 53 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,45,46] : Array (Fin 53))[i.val]!
def bankSeat (i : Fin 17) : Fin 53 := (#[14,15,16,17,18,19,20,21,22,23,44,47,48,49,50,51,52] : Array (Fin 53))[i.val]!
def maskedTailNat (i : Fin 17) : ℕ := (#[0,1,2,3,4,5,6,7,8,12,16,9,10,11,12,13,14] : Array ℕ)[i.val]!
def middleDecode (s : Fin 53) : Fin 36 ⊕ Fin 17 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inr 9,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inl 29,.inl 30,.inl 31,.inl 32,.inl 33,.inr 10,.inl 34,.inl 35,.inr 11,.inr 12,.inr 13,.inr 14,.inr 15,.inr 16] : Array (Fin 36 ⊕ Fin 17))[s.val]!

theorem seat_readback (s : Fin 53) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 36) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,469,470,471,472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,429]
  | 1 => [9,10,11,12,13,14,15,16,17,470,469,471,472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,430]
  | 2 => [18,19,20,21,22,23,24,25,26,471,469,470,472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,431]
  | 3 => [27,28,29,30,31,32,33,34,35,472,469,470,471,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,432]
  | 4 => [36,37,38,39,40,41,42,43,44,473,469,470,471,472,474,475,476,477,478,479,480,481,482,483,484,485,486,487,433]
  | 5 => [45,46,47,48,49,50,51,52,53,474,469,470,471,472,473,475,476,477,478,479,480,481,482,483,484,485,486,487,434]
  | 6 => [54,55,56,57,58,59,60,61,62,475,469,470,471,472,473,474,476,477,478,479,480,481,482,483,484,485,486,487,435]
  | 7 => [63,64,65,66,67,68,69,70,71,476,469,470,471,472,473,474,475,477,478,479,480,481,482,483,484,485,486,487,436]
  | 8 => [72,73,74,75,76,77,78,79,80,477,469,470,471,472,473,474,475,476,478,479,480,481,482,483,484,485,486,487,451]
  | 9 => [81,82,83,84,85,86,87,88,89,478,469,470,471,472,473,474,475,476,477,479,480,481,482,483,484,485,486,487,452]
  | 10 => [90,91,92,93,94,95,96,97,98,479,469,470,471,472,473,474,475,476,477,478,480,481,482,483,484,485,486,487,453]
  | 11 => [99,100,101,102,103,104,105,106,107,480,469,470,471,472,473,474,475,476,477,478,479,481,482,483,484,485,486,487,454]
  | 12 => [108,109,110,111,112,113,114,115,116,481,469,470,471,472,473,474,475,476,477,478,479,480,482,483,484,485,486,487,455]
  | 13 => [117,118,119,120,121,122,123,124,125,482,469,470,471,472,473,474,475,476,477,478,479,480,481,483,484,485,486,487,456]
  | 14 => [225,226,227,228,229,230,231,232,233,234,483,469,470,471,472,473,474,475,476,477,478,479,480,481,482,442,437,438,439]
  | 15 => [235,236,237,238,239,240,241,242,243,244,484,469,470,471,472,473,474,475,476,477,478,479,480,481,482,443,437,438,439]
  | 16 => [245,246,247,248,249,250,251,252,253,254,485,469,470,471,472,473,474,475,476,477,478,479,480,481,482,444,437,438,439]
  | 17 => [255,256,257,258,259,260,261,262,263,264,486,469,470,471,472,473,474,475,476,477,478,479,480,481,482,445,437,438,439]
  | 18 => [265,266,267,268,269,270,271,272,273,274,487,469,470,471,472,473,474,475,476,477,478,479,480,481,482,446,437,438,439]
  | 19 => [275,276,277,278,279,280,281,282,283,284,488,469,470,471,472,473,474,475,476,477,478,479,480,481,482,447,437,438,439]
  | 20 => [285,286,287,288,289,290,291,292,293,294,489,469,470,471,472,473,474,475,476,477,478,479,480,481,482,448,437,438,439]
  | 21 => [295,296,297,298,299,300,301,302,303,304,490,469,470,471,472,473,474,475,476,477,478,479,480,481,482,449,437,438,439]
  | 22 => [305,306,307,308,309,310,311,312,313,314,491,469,470,471,472,473,474,475,476,477,478,479,480,481,482,450,437,438,439]
  | 23 => [315,316,317,318,319,320,321,322,323,324,325,326,327,492,469,470,471,472,473,474,475,476,477,478,479,480,481,482,422]
  | 24 => [328,329,330,331,332,333,334,335,336,337,338,339,340,493,469,470,471,472,473,474,475,476,477,478,479,480,481,482,423]
  | 25 => [341,342,343,344,345,346,347,348,349,350,351,352,353,494,469,470,471,472,473,474,475,476,477,478,479,480,481,482,424]
  | 26 => [354,355,356,357,358,359,360,361,362,363,364,365,366,495,469,470,471,472,473,474,475,476,477,478,479,480,481,482,425]
  | 27 => [367,368,369,370,371,372,373,374,375,376,377,378,379,496,469,470,471,472,473,474,475,476,477,478,479,480,481,482,426]
  | 28 => [380,381,382,383,384,385,386,387,388,389,390,391,392,497,469,470,471,472,473,474,475,476,477,478,479,480,481,482,427]
  | 29 => [393,394,395,396,397,398,399,400,401,402,403,404,405,406,511,498,499,500,501,502,503,504,505,506,510,437,438,439,440]
  | 30 => [407,408,409,410,411,412,413,414,415,416,417,418,419,420,512,498,499,500,501,502,503,504,505,506,510,438,437,439,440]
  | 31 => [421,610,611,612,613,614,615,616,617,618,619,620,621,622,513,498,499,500,501,502,503,504,505,506,510,439,437,438,440]
  | 32 => [623,624,625,626,627,628,629,630,631,632,633,634,635,636,514,498,499,500,501,502,503,504,505,506,510,440,437,438,439]
  | 33 => [637,638,639,640,641,642,643,644,645,646,647,648,649,650,515,498,499,500,501,502,503,504,505,506,510,441,437,438,439]
  | 34 => [661,662,663,664,665,666,667,668,669,670,671,508,498,499,500,501,502,503,504,505,506,468,460,461,462,463,464,465,467]
  | 35 => [672,673,674,675,676,677,678,679,680,681,682,683,509,498,499,500,501,502,503,504,505,506,466,460,461,462,463,464,465]
  | _ => []


abbrev frameR12 : MidFrames 76 mass := catalogFrames massFits massOverlap (12 : Fin 17)

private theorem unitOK (i : Fin 36) : UnitListOK 798 (start 12) (mass 12) 29 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR12 : UnitBlock (I:=Fin 36) (b:=76) (lab roster (12 : Fin 17)) :=
  listedUnitBlock (lab roster 12) (label_readback 12) unitLabel unitOK

def donor (i : Fin 17) : Fin 17 :=
  ⟨owner i % 17,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 17) :
    CatalogBankOK (r:=798) (b:=76) (M:=mass) (next:=next) (donor i) (12 : Fin 17) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 798 76 (mass (donor i)) (mass (next (donor i))) 47
    (mass (donor i)-(76-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 17) : (spec i).receiverStart = start 12 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 17) : next (donor i) ≠ 12 := by
  fin_cases i <;> decide +kernel

def catalogBankR12 (i : Fin 17) : CatalogBank roster next frameR12 (12 : Fin 17) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 12) (label_readback 12) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR12 : CatalogMiddle roster next frameR12 (12 : Fin 17) (Fin 36) (Fin 17) (Fin 53) where
  unit := unitBlockR12
  bank := catalogBankR12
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

private theorem maskPaint (i : Fin 17) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 12 := by
  fin_cases i <;> decide +kernel

def maskR12 (i : Fin 17) : CatalogMaskTrace (middleR12.bank i) coreWidth tailWidth ink where
  room := massOverlap (donor i) (next (donor i))
  fit := tailFit (donor i)
  cutoff := bankCutoff i
  frame_eq := rfl
  tail_cap := tailBound (donor i)
  donor_eq := catalog_frozen_donor roster (bankOKActual i) _ (label_readback (donor i)) (bankDonorStart i)
  successor_eq := catalog_frozen_successor roster (bankOKActual i) _ (label_readback (next (donor i)))
    (bankSuccessorStart i)
  tailIndex := ⟨maskedTailNat i,tailIndexFits i⟩
  survives := catalog_survivors_ge (middleR12.bank i) _ (survivalCheck i)
  paints := Fin.ext (maskPaint i)

private theorem mask_ordered_eval_check (i : Fin 17) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 53) (i : Fin 17) (h : middleR12.decode s = .inr i)
    (k : Fin (middleR12.bank i).spec.survivors.length) :
    (thirdData.labels s)[((middleR12.bank i).order (.inl (.inr k))).val]! =
      start (middleR12.bank i).donor + coreWidth (middleR12.bank i).donor
        + (maskR12 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (thirdLabels s)[((middleR12.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR12.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR12
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R12
