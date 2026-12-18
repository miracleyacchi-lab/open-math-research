import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import PilotA16B78C139R0Bank
import PairedInputA16B78C139RawR0
import SplitR2UnitMiddle171

namespace RectangularH3.SmallWide.Paired186.InputA16B78C139.R0
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot16_78_139_R0
noncomputable section

def unitSeat (i : Fin 32) : Fin 46 := (#[0,1,2,3,4,5,6,7,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,37,38,39,40,41,42,43,44,45] : Array (Fin 46))[i.val]!
def bankSeat (i : Fin 14) : Fin 46 := (#[8,9,10,11,12,13,14,30,31,32,33,34,35,36] : Array (Fin 46))[i.val]!
def maskedTailNat (i : Fin 14) : ℕ := (#[0,1,2,3,4,5,6,4,5,6,7,9,10,11] : Array ℕ)[i.val]!
def middleDecode (s : Fin 46) : Fin 32 ⊕ Fin 14 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inr 7,.inr 8,.inr 9,.inr 10,.inr 11,.inr 12,.inr 13,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inl 29,.inl 30,.inl 31] : Array (Fin 32 ⊕ Fin 14))[s.val]!

theorem seat_readback (s : Fin 46) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 32) : List ℕ :=
  match i.val with
  | 0 => [46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,657,658,659,660,661,662,663,664,665,666,667,668,669,670,671,672,673]
  | 1 => [61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,658,657,659,660,661,662,663,664,665,666,667,668,669,670,671,672,673]
  | 2 => [76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,659,657,658,660,661,662,663,664,665,666,667,668,669,670,671,672,673]
  | 3 => [91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,660,657,658,659,661,662,663,664,665,666,667,668,669,670,671,672,673]
  | 4 => [106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,661,657,658,659,660,662,663,664,665,666,667,668,669,670,671,672,673]
  | 5 => [121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,662,657,658,659,660,661,663,664,665,666,667,668,669,670,671,672,673]
  | 6 => [136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,663,657,658,659,660,661,662,664,665,666,667,668,669,670,671,672,673]
  | 7 => [151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,664,657,658,659,660,661,662,663,665,666,667,668,669,670,671,672,673]
  | 8 => [271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,672,657,658,659,660,661,662,663,664,673,630]
  | 9 => [292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,673,657,658,659,660,661,662,663,664,672,631]
  | 10 => [313,314,315,316,317,674,657,658,659,660,661,662,663,664,672,689,687,688,690,691,692,693,694,695,696,697,698,699,700,701,702,703]
  | 11 => [318,319,320,321,322,665,657,658,659,660,661,662,663,664,612,690,687,688,689,691,692,693,694,695,696,697,698,699,700,701,702,703]
  | 12 => [323,324,325,326,327,666,657,658,659,660,661,662,663,664,613,691,687,688,689,690,692,693,694,695,696,697,698,699,700,701,702,703]
  | 13 => [328,329,330,331,332,667,657,658,659,660,661,662,663,664,614,692,687,688,689,690,691,693,694,695,696,697,698,699,700,701,702,703]
  | 14 => [333,334,335,336,337,668,657,658,659,660,661,662,663,664,615,693,687,688,689,690,691,692,694,695,696,697,698,699,700,701,702,703]
  | 15 => [338,339,340,341,342,669,657,658,659,660,661,662,663,664,616,694,687,688,689,690,691,692,693,695,696,697,698,699,700,701,702,703]
  | 16 => [343,344,345,346,347,670,657,658,659,660,661,662,663,664,628,695,687,688,689,690,691,692,693,694,696,697,698,699,700,701,702,703]
  | 17 => [348,349,350,351,352,671,657,658,659,660,661,662,663,664,629,696,687,688,689,690,691,692,693,694,695,697,698,699,700,701,702,703]
  | 18 => [353,354,355,356,357,358,359,360,361,362,363,364,365,366,682,675,676,677,678,679,680,681,626,617,618,619,620,621,622,623,624,625]
  | 19 => [367,368,369,370,371,372,373,374,375,376,377,378,379,380,683,675,676,677,678,679,680,681,627,617,618,619,620,621,622,623,624,625]
  | 20 => [381,382,383,384,385,386,387,388,389,390,391,392,393,394,395,396,397,398,399,684,675,676,677,678,679,680,681,636,632,633,634,635]
  | 21 => [400,401,402,403,404,405,685,675,676,677,678,679,680,681,610,687,688,689,690,691,692,693,694,695,696,697,698,699,700,701,702,703]
  | 22 => [406,407,408,409,410,411,686,675,676,677,678,679,680,681,611,688,687,689,690,691,692,693,694,695,696,697,698,699,700,701,702,703]
  | 23 => [548,549,550,551,552,617,618,619,620,621,622,623,624,625,626,697,687,688,689,690,691,692,693,694,695,696,698,699,700,701,702,703]
  | 24 => [553,554,555,556,557,618,617,619,620,621,622,623,624,625,626,698,687,688,689,690,691,692,693,694,695,696,697,699,700,701,702,703]
  | 25 => [558,559,560,561,562,619,617,618,620,621,622,623,624,625,626,699,687,688,689,690,691,692,693,694,695,696,697,698,700,701,702,703]
  | 26 => [563,564,565,566,567,620,617,618,619,621,622,623,624,625,626,700,687,688,689,690,691,692,693,694,695,696,697,698,699,701,702,703]
  | 27 => [568,569,570,571,572,621,617,618,619,620,622,623,624,625,626,701,687,688,689,690,691,692,693,694,695,696,697,698,699,700,702,703]
  | 28 => [573,574,575,576,577,622,617,618,619,620,621,623,624,625,626,702,687,688,689,690,691,692,693,694,695,696,697,698,699,700,701,703]
  | 29 => [578,579,580,581,582,623,617,618,619,620,621,622,624,625,626,703,687,688,689,690,691,692,693,694,695,696,697,698,699,700,701,702]
  | 30 => [583,584,585,586,587,588,589,590,591,592,593,594,595,596,597,598,599,600,601,602,603,604,624,617,618,619,620,621,622,623,625,626]
  | 31 => [605,606,607,608,609,640,641,642,643,644,645,646,647,648,649,650,651,652,653,654,655,656,625,617,618,619,620,621,622,623,624,626]
  | _ => []


abbrev frameR0 : MidFrames 78 mass := catalogFrames massFits massOverlap (0 : Fin 16)

private theorem unitOK (i : Fin 32) : UnitListOK 751 (start 0) (mass 0) 32 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR0 : UnitBlock (I:=Fin 32) (b:=78) (lab roster (0 : Fin 16)) :=
  listedUnitBlock (lab roster 0) (label_readback 0) unitLabel unitOK

def donor (i : Fin 14) : Fin 16 :=
  ⟨owner i % 16,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 14) :
    CatalogBankOK (r:=751) (b:=78) (M:=mass) (next:=next) (donor i) (0 : Fin 16) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 751 78 (mass (donor i)) (mass (next (donor i))) 46
    (mass (donor i)-(78-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 14) : (spec i).receiverStart = start 0 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 14) : next (donor i) ≠ 0 := by
  fin_cases i <;> decide +kernel

def catalogBankR0 (i : Fin 14) : CatalogBank roster next frameR0 (0 : Fin 16) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 0) (label_readback 0) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR0 : CatalogMiddle roster next frameR0 (0 : Fin 16) (Fin 32) (Fin 14) (Fin 46) where
  unit := unitBlockR0
  bank := catalogBankR0
  decode := middleDecode

private theorem bankCutoff (i : Fin 14) : (spec i).cutoff = coreWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankDonorStart (i : Fin 14) : (spec i).donorStart = start (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankSuccessorStart (i : Fin 14) : (spec i).successorStart = start (next (donor i)) := by
  fin_cases i <;> decide +kernel

private theorem tailIndexFits (i : Fin 14) : maskedTailNat i < tailWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem survivalCheck (i : Fin 14) :
    (spec i).survivors.all (fun k => decide (maskedTailNat i ≤ k)) = true := by
  fin_cases i <;> decide +kernel

private theorem maskPaint (i : Fin 14) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 0 := by
  fin_cases i <;> decide +kernel

def maskR0 (i : Fin 14) : CatalogMaskTrace (middleR0.bank i) coreWidth tailWidth ink where
  room := massOverlap (donor i) (next (donor i))
  fit := tailFit (donor i)
  cutoff := bankCutoff i
  frame_eq := rfl
  tail_cap := tailBound (donor i)
  donor_eq := catalog_frozen_donor roster (bankOKActual i) _ (label_readback (donor i)) (bankDonorStart i)
  successor_eq := catalog_frozen_successor roster (bankOKActual i) _ (label_readback (next (donor i)))
    (bankSuccessorStart i)
  tailIndex := ⟨maskedTailNat i,tailIndexFits i⟩
  survives := catalog_survivors_ge (middleR0.bank i) _ (survivalCheck i)
  paints := Fin.ext (maskPaint i)

private theorem mask_ordered_eval_check (i : Fin 14) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 46) (i : Fin 14) (h : middleR0.decode s = .inr i)
    (k : Fin (middleR0.bank i).spec.survivors.length) :
    (thirdData.labels s)[((middleR0.bank i).order (.inl (.inr k))).val]! =
      start (middleR0.bank i).donor + coreWidth (middleR0.bank i).donor
        + (maskR0 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (thirdLabels s)[((middleR0.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR0.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR0
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA16B78C139.R0
