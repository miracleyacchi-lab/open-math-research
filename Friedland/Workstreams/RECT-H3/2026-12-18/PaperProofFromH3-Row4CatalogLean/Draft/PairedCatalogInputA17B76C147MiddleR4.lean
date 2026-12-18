import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import PilotA17B76C147R4Bank
import PairedInputA17B76C147RawR4
import SplitR2UnitMiddle171

namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R4
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R4
noncomputable section

def unitSeat (i : Fin 36) : Fin 53 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,43,44,45,46,50,51,52] : Array (Fin 53))[i.val]!
def bankSeat (i : Fin 17) : Fin 53 := (#[29,30,31,32,33,34,35,36,37,38,39,40,41,42,47,48,49] : Array (Fin 53))[i.val]!
def maskedTailNat (i : Fin 17) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,10,11,13,17,14,15,17] : Array ℕ)[i.val]!
def middleDecode (s : Fin 53) : Fin 36 ⊕ Fin 17 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inr 9,.inr 10,.inr 11,.inr 12,.inr 13,.inl 29,.inl 30,.inl 31,.inl 32,.inr 14,.inr 15,.inr 16,.inl 33,.inl 34,.inl 35] : Array (Fin 36 ⊕ Fin 17))[s.val]!

theorem seat_readback (s : Fin 53) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 36) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,54]
  | 1 => [9,10,11,12,13,14,15,16,17,94,93,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,55]
  | 2 => [18,19,20,21,22,23,24,25,26,95,93,94,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,56]
  | 3 => [27,28,29,30,31,32,33,34,35,96,93,94,95,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,57]
  | 4 => [36,37,38,39,40,41,42,43,44,97,93,94,95,96,98,99,100,101,102,103,104,105,106,107,108,109,110,111,58]
  | 5 => [45,234,235,236,237,238,239,240,241,98,93,94,95,96,97,99,100,101,102,103,104,105,106,107,108,109,110,111,59]
  | 6 => [242,243,244,245,246,247,248,249,250,99,93,94,95,96,97,98,100,101,102,103,104,105,106,107,108,109,110,111,60]
  | 7 => [251,252,253,254,255,256,257,258,259,100,93,94,95,96,97,98,99,101,102,103,104,105,106,107,108,109,110,111,61]
  | 8 => [260,261,262,263,264,265,266,267,268,101,93,94,95,96,97,98,99,100,102,103,104,105,106,107,108,109,110,111,62]
  | 9 => [269,270,271,272,273,274,275,276,277,102,93,94,95,96,97,98,99,100,101,103,104,105,106,107,108,109,110,111,63]
  | 10 => [278,279,280,281,282,283,284,285,286,103,93,94,95,96,97,98,99,100,101,102,104,105,106,107,108,109,110,111,64]
  | 11 => [287,288,289,290,291,292,293,294,295,104,93,94,95,96,97,98,99,100,101,102,103,105,106,107,108,109,110,111,65]
  | 12 => [296,297,298,299,300,301,302,303,304,105,93,94,95,96,97,98,99,100,101,102,103,104,106,107,108,109,110,111,66]
  | 13 => [305,306,307,308,309,310,311,312,313,106,93,94,95,96,97,98,99,100,101,102,103,104,105,107,108,109,110,111,67]
  | 14 => [314,315,316,317,318,319,320,321,322,107,93,94,95,96,97,98,99,100,101,102,103,104,105,106,108,109,110,111,68]
  | 15 => [323,324,325,326,327,328,329,330,331,108,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,109,110,111,69]
  | 16 => [332,333,334,335,336,337,338,339,340,109,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,110,111,70]
  | 17 => [341,342,343,344,345,346,347,348,349,110,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,111,71]
  | 18 => [350,351,352,353,354,355,356,357,358,111,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,72]
  | 19 => [359,360,361,362,363,364,365,366,367,112,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,73]
  | 20 => [368,369,370,371,372,373,374,375,376,113,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,74]
  | 21 => [377,378,379,380,381,382,383,384,385,114,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,75]
  | 22 => [386,387,388,389,390,391,392,393,394,115,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,76]
  | 23 => [395,396,397,398,399,400,401,402,403,116,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,77]
  | 24 => [404,405,406,407,408,409,410,411,412,117,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,78]
  | 25 => [413,414,415,416,417,418,419,420,421,118,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,79]
  | 26 => [422,423,424,425,426,427,428,429,430,119,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,80]
  | 27 => [431,432,433,434,435,436,437,438,439,120,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,81]
  | 28 => [440,441,442,443,444,445,446,447,448,121,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,82]
  | 29 => [586,587,588,589,590,591,592,593,594,595,596,597,598,599,136,122,123,124,125,126,127,128,129,130,131,132,133,135,49]
  | 30 => [600,601,602,603,604,605,606,607,608,609,610,611,612,613,137,122,123,124,125,126,127,128,129,130,131,132,133,135,50]
  | 31 => [614,615,616,617,618,619,620,621,622,623,624,625,626,627,138,122,123,124,125,126,127,128,129,130,131,132,133,135,51]
  | 32 => [628,629,630,631,632,633,634,635,636,637,638,639,640,641,642,134,122,123,124,125,126,127,128,129,130,131,132,133,48]
  | 33 => [716,717,718,719,720,721,722,723,724,725,726,727,728,729,730,731,732,733,734,735,736,737,738,739,740,741,91,89,90]
  | 34 => [742,743,744,745,746,747,748,749,750,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,767,768,769,46]
  | 35 => [770,771,772,773,774,775,776,777,778,779,780,781,782,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797,47]
  | _ => []


abbrev frameR4 : MidFrames 76 mass := catalogFrames massFits massOverlap (4 : Fin 17)

private theorem unitOK (i : Fin 36) : UnitListOK 798 (start 4) (mass 4) 29 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR4 : UnitBlock (I:=Fin 36) (b:=76) (lab roster (4 : Fin 17)) :=
  listedUnitBlock (lab roster 4) (label_readback 4) unitLabel unitOK

def donor (i : Fin 17) : Fin 17 :=
  ⟨owner i % 17,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 17) :
    CatalogBankOK (r:=798) (b:=76) (M:=mass) (next:=next) (donor i) (4 : Fin 17) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 798 76 (mass (donor i)) (mass (next (donor i))) 47
    (mass (donor i)-(76-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 17) : (spec i).receiverStart = start 4 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 17) : next (donor i) ≠ 4 := by
  fin_cases i <;> decide +kernel

def catalogBankR4 (i : Fin 17) : CatalogBank roster next frameR4 (4 : Fin 17) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 4) (label_readback 4) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR4 : CatalogMiddle roster next frameR4 (4 : Fin 17) (Fin 36) (Fin 17) (Fin 53) where
  unit := unitBlockR4
  bank := catalogBankR4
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

private theorem maskPaint (i : Fin 17) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 4 := by
  fin_cases i <;> decide +kernel

def maskR4 (i : Fin 17) : CatalogMaskTrace (middleR4.bank i) coreWidth tailWidth ink where
  room := massOverlap (donor i) (next (donor i))
  fit := tailFit (donor i)
  cutoff := bankCutoff i
  frame_eq := rfl
  tail_cap := tailBound (donor i)
  donor_eq := catalog_frozen_donor roster (bankOKActual i) _ (label_readback (donor i)) (bankDonorStart i)
  successor_eq := catalog_frozen_successor roster (bankOKActual i) _ (label_readback (next (donor i)))
    (bankSuccessorStart i)
  tailIndex := ⟨maskedTailNat i,tailIndexFits i⟩
  survives := catalog_survivors_ge (middleR4.bank i) _ (survivalCheck i)
  paints := Fin.ext (maskPaint i)

private theorem mask_ordered_eval_check (i : Fin 17) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 53) (i : Fin 17) (h : middleR4.decode s = .inr i)
    (k : Fin (middleR4.bank i).spec.survivors.length) :
    (thirdData.labels s)[((middleR4.bank i).order (.inl (.inr k))).val]! =
      start (middleR4.bank i).donor + coreWidth (middleR4.bank i).donor
        + (maskR4 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (thirdLabels s)[((middleR4.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR4.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR4
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R4
