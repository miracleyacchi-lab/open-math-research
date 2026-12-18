import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import PilotA17B76C147R16Bank
import PairedInputA17B76C147RawR16
import SplitR2UnitMiddle171

namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R16
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R16
noncomputable section

def unitSeat (i : Fin 36) : Fin 53 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,39,40,41,42,43,44,45] : Array (Fin 53))[i.val]!
def bankSeat (i : Fin 17) : Fin 53 := (#[13,14,15,16,17,18,19,20,37,38,46,47,48,49,50,51,52] : Array (Fin 53))[i.val]!
def maskedTailNat (i : Fin 17) : ℕ := (#[0,1,2,3,4,5,6,8,16,17,15,8,9,10,11,13,14] : Array ℕ)[i.val]!
def middleDecode (s : Fin 53) : Fin 36 ⊕ Fin 17 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inr 8,.inr 9,.inl 29,.inl 30,.inl 31,.inl 32,.inl 33,.inl 34,.inl 35,.inr 10,.inr 11,.inr 12,.inr 13,.inr 14,.inr 15,.inr 16] : Array (Fin 36 ⊕ Fin 17))[s.val]!

theorem seat_readback (s : Fin 53) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 36) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,657,658,659,660,661,662,663,664,665,666,667,668,669,670,671,672,673,674,675,617]
  | 1 => [9,10,11,12,13,14,15,16,17,658,657,659,660,661,662,663,664,665,666,667,668,669,670,671,672,673,674,675,618]
  | 2 => [18,19,20,21,22,23,24,25,26,659,657,658,660,661,662,663,664,665,666,667,668,669,670,671,672,673,674,675,619]
  | 3 => [27,28,29,30,31,32,33,34,35,660,657,658,659,661,662,663,664,665,666,667,668,669,670,671,672,673,674,675,620]
  | 4 => [36,37,38,39,40,41,42,43,44,661,657,658,659,660,662,663,664,665,666,667,668,669,670,671,672,673,674,675,621]
  | 5 => [45,46,47,48,49,50,51,52,53,662,657,658,659,660,661,663,664,665,666,667,668,669,670,671,672,673,674,675,622]
  | 6 => [54,55,56,57,58,59,60,61,62,663,657,658,659,660,661,662,664,665,666,667,668,669,670,671,672,673,674,675,639]
  | 7 => [63,64,65,66,67,68,69,70,71,664,657,658,659,660,661,662,663,665,666,667,668,669,670,671,672,673,674,675,640]
  | 8 => [72,73,74,75,76,77,78,79,80,665,657,658,659,660,661,662,663,664,666,667,668,669,670,671,672,673,674,675,641]
  | 9 => [81,82,83,84,85,86,87,88,89,666,657,658,659,660,661,662,663,664,665,667,668,669,670,671,672,673,674,675,642]
  | 10 => [90,91,92,93,94,95,96,97,98,667,657,658,659,660,661,662,663,664,665,666,668,669,670,671,672,673,674,675,643]
  | 11 => [99,100,101,102,103,104,105,106,107,668,657,658,659,660,661,662,663,664,665,666,667,669,670,671,672,673,674,675,644]
  | 12 => [108,109,110,111,112,113,114,115,116,669,657,658,659,660,661,662,663,664,665,666,667,668,670,671,672,673,674,675,645]
  | 13 => [196,197,198,199,200,201,202,203,204,670,657,658,659,660,661,662,663,664,665,666,667,668,669,630,623,624,625,626,627]
  | 14 => [205,206,207,208,209,210,211,212,213,671,657,658,659,660,661,662,663,664,665,666,667,668,669,631,623,624,625,626,627]
  | 15 => [214,215,216,217,218,219,220,221,222,672,657,658,659,660,661,662,663,664,665,666,667,668,669,632,623,624,625,626,627]
  | 16 => [223,224,225,226,227,228,229,230,231,673,657,658,659,660,661,662,663,664,665,666,667,668,669,633,623,624,625,626,627]
  | 17 => [232,233,234,235,236,237,238,239,240,674,657,658,659,660,661,662,663,664,665,666,667,668,669,634,623,624,625,626,627]
  | 18 => [241,242,243,244,245,246,247,248,249,675,657,658,659,660,661,662,663,664,665,666,667,668,669,635,623,624,625,626,627]
  | 19 => [250,251,252,253,254,255,256,257,258,676,657,658,659,660,661,662,663,664,665,666,667,668,669,636,623,624,625,626,627]
  | 20 => [259,260,261,262,263,264,265,266,267,677,657,658,659,660,661,662,663,664,665,666,667,668,669,637,623,624,625,626,627]
  | 21 => [268,269,270,271,272,273,274,275,276,678,657,658,659,660,661,662,663,664,665,666,667,668,669,638,623,624,625,626,627]
  | 22 => [277,278,279,280,281,282,283,284,285,286,679,657,658,659,660,661,662,663,664,665,666,667,668,669,651,647,648,649,650]
  | 23 => [287,288,289,290,291,292,293,294,295,296,297,298,299,300,680,657,658,659,660,661,662,663,664,665,666,667,668,669,610]
  | 24 => [301,302,303,304,305,306,307,308,309,310,311,312,313,314,681,657,658,659,660,661,662,663,664,665,666,667,668,669,611]
  | 25 => [315,316,317,318,319,320,321,322,323,324,325,326,327,328,682,657,658,659,660,661,662,663,664,665,666,667,668,669,612]
  | 26 => [329,330,331,332,333,334,335,336,337,338,339,340,341,342,683,657,658,659,660,661,662,663,664,665,666,667,668,669,613]
  | 27 => [343,344,345,346,347,348,349,350,351,352,353,354,355,356,684,657,658,659,660,661,662,663,664,665,666,667,668,669,614]
  | 28 => [357,358,359,360,361,362,363,364,365,366,367,368,369,370,685,657,658,659,660,661,662,663,664,665,666,667,668,669,615]
  | 29 => [391,392,393,394,395,396,397,398,399,400,401,402,403,404,697,686,687,688,689,690,691,692,694,623,624,625,626,627,628]
  | 30 => [405,406,407,408,409,410,411,412,413,414,415,416,417,418,698,686,687,688,689,690,691,692,694,624,623,625,626,627,628]
  | 31 => [419,420,421,422,423,424,425,426,427,428,429,430,431,432,699,686,687,688,689,690,691,692,694,625,623,624,626,627,628]
  | 32 => [433,434,435,436,437,438,439,440,441,442,443,444,445,446,700,686,687,688,689,690,691,692,694,626,623,624,625,627,628]
  | 33 => [447,448,449,450,451,452,453,454,455,456,457,458,459,460,701,686,687,688,689,690,691,692,694,627,623,624,625,626,628]
  | 34 => [461,462,463,464,465,466,467,468,469,470,471,472,473,474,702,686,687,688,689,690,691,692,694,628,623,624,625,626,627]
  | 35 => [475,476,477,478,479,480,481,482,483,484,485,486,487,488,703,686,687,688,689,690,691,692,694,629,623,624,625,626,627]
  | _ => []


abbrev frameR16 : MidFrames 76 mass := catalogFrames massFits massOverlap (16 : Fin 17)

private theorem unitOK (i : Fin 36) : UnitListOK 798 (start 16) (mass 16) 29 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR16 : UnitBlock (I:=Fin 36) (b:=76) (lab roster (16 : Fin 17)) :=
  listedUnitBlock (lab roster 16) (label_readback 16) unitLabel unitOK

def donor (i : Fin 17) : Fin 17 :=
  ⟨owner i % 17,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 17) :
    CatalogBankOK (r:=798) (b:=76) (M:=mass) (next:=next) (donor i) (16 : Fin 17) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 798 76 (mass (donor i)) (mass (next (donor i))) 47
    (mass (donor i)-(76-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 17) : (spec i).receiverStart = start 16 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 17) : next (donor i) ≠ 16 := by
  fin_cases i <;> decide +kernel

def catalogBankR16 (i : Fin 17) : CatalogBank roster next frameR16 (16 : Fin 17) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 16) (label_readback 16) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR16 : CatalogMiddle roster next frameR16 (16 : Fin 17) (Fin 36) (Fin 17) (Fin 53) where
  unit := unitBlockR16
  bank := catalogBankR16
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

private theorem maskPaint (i : Fin 17) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 16 := by
  fin_cases i <;> decide +kernel

def maskR16 (i : Fin 17) : CatalogMaskTrace (middleR16.bank i) coreWidth tailWidth ink where
  room := massOverlap (donor i) (next (donor i))
  fit := tailFit (donor i)
  cutoff := bankCutoff i
  frame_eq := rfl
  tail_cap := tailBound (donor i)
  donor_eq := catalog_frozen_donor roster (bankOKActual i) _ (label_readback (donor i)) (bankDonorStart i)
  successor_eq := catalog_frozen_successor roster (bankOKActual i) _ (label_readback (next (donor i)))
    (bankSuccessorStart i)
  tailIndex := ⟨maskedTailNat i,tailIndexFits i⟩
  survives := catalog_survivors_ge (middleR16.bank i) _ (survivalCheck i)
  paints := Fin.ext (maskPaint i)

private theorem mask_ordered_eval_check (i : Fin 17) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 53) (i : Fin 17) (h : middleR16.decode s = .inr i)
    (k : Fin (middleR16.bank i).spec.survivors.length) :
    (thirdData.labels s)[((middleR16.bank i).order (.inl (.inr k))).val]! =
      start (middleR16.bank i).donor + coreWidth (middleR16.bank i).donor
        + (maskR16 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (thirdLabels s)[((middleR16.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR16.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR16
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R16
