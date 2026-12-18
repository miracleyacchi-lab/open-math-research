import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import PilotA17B76C147R2Bank
import PairedInputA17B76C147RawR2
import SplitR2UnitMiddle171

namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R2
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R2
noncomputable section

def unitSeat (i : Fin 31) : Fin 53 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,51,52] : Array (Fin 53))[i.val]!
def bankSeat (i : Fin 22) : Fin 53 := (#[29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50] : Array (Fin 53))[i.val]!
def maskedTailNat (i : Fin 22) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,10,12,13,14,15] : Array ℕ)[i.val]!
def middleDecode (s : Fin 53) : Fin 31 ⊕ Fin 22 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inr 9,.inr 10,.inr 11,.inr 12,.inr 13,.inr 14,.inr 15,.inr 16,.inr 17,.inr 18,.inr 19,.inr 20,.inr 21,.inl 29,.inl 30] : Array (Fin 31 ⊕ Fin 22))[s.val]!

theorem seat_readback (s : Fin 53) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 31) : List ℕ :=
  match i.val with
  | 0 => [140,141,142,143,144,145,146,147,148,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,768,767]
  | 1 => [149,150,151,152,153,154,155,156,157,1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,769,767]
  | 2 => [158,159,160,161,162,163,164,165,166,2,0,1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,770,767]
  | 3 => [167,168,169,170,171,172,173,174,175,3,0,1,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,771,767]
  | 4 => [176,177,178,179,180,181,182,183,184,4,0,1,2,3,5,6,7,8,9,10,11,12,13,14,15,16,17,772,767]
  | 5 => [185,186,187,188,189,190,191,192,193,5,0,1,2,3,4,6,7,8,9,10,11,12,13,14,15,16,17,773,767]
  | 6 => [194,195,196,197,198,199,200,201,202,6,0,1,2,3,4,5,7,8,9,10,11,12,13,14,15,16,17,774,767]
  | 7 => [203,204,205,206,207,208,209,210,211,7,0,1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,775,767]
  | 8 => [212,213,214,215,216,217,218,219,220,8,0,1,2,3,4,5,6,7,9,10,11,12,13,14,15,16,17,776,767]
  | 9 => [221,222,223,224,225,226,227,228,229,9,0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,777,767]
  | 10 => [230,231,232,233,234,235,236,237,238,10,0,1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,778,767]
  | 11 => [239,240,241,242,243,244,245,246,247,11,0,1,2,3,4,5,6,7,8,9,10,12,13,14,15,16,17,779,767]
  | 12 => [248,249,250,251,252,253,254,255,256,12,0,1,2,3,4,5,6,7,8,9,10,11,13,14,15,16,17,780,767]
  | 13 => [257,258,259,260,261,262,263,264,265,13,0,1,2,3,4,5,6,7,8,9,10,11,12,14,15,16,17,792,791]
  | 14 => [266,267,268,269,270,271,272,273,274,275,14,0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,16,17,751]
  | 15 => [276,277,278,279,280,281,282,283,284,285,15,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,752]
  | 16 => [286,287,288,289,290,291,292,293,294,295,16,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,753]
  | 17 => [296,297,298,299,300,301,302,303,304,305,17,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,754]
  | 18 => [306,307,308,309,310,311,312,313,314,315,18,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,755]
  | 19 => [316,317,318,319,320,321,322,323,324,325,19,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,756]
  | 20 => [326,327,328,329,330,331,332,333,334,335,20,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,757]
  | 21 => [336,337,338,339,340,341,342,343,344,345,21,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,758]
  | 22 => [346,347,348,349,350,351,352,353,354,355,22,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,759]
  | 23 => [356,357,358,359,360,361,362,363,364,365,23,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,760]
  | 24 => [366,367,368,369,370,371,372,373,374,375,24,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,761]
  | 25 => [376,377,378,379,380,381,382,383,384,385,25,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,762]
  | 26 => [386,387,388,389,390,391,392,393,394,395,26,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,763]
  | 27 => [396,397,398,399,400,401,402,403,404,405,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,764]
  | 28 => [406,407,408,409,410,411,412,413,414,415,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,765]
  | 29 => [701,702,703,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,719,720,721,722,723,797,791,793,794,795,796]
  | 30 => [724,725,726,727,728,729,730,731,732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747,748,749,750,767,768]
  | _ => []


abbrev frameR2 : MidFrames 76 mass := catalogFrames massFits massOverlap (2 : Fin 17)

private theorem unitOK (i : Fin 31) : UnitListOK 798 (start 2) (mass 2) 29 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR2 : UnitBlock (I:=Fin 31) (b:=76) (lab roster (2 : Fin 17)) :=
  listedUnitBlock (lab roster 2) (label_readback 2) unitLabel unitOK

def donor (i : Fin 22) : Fin 17 :=
  ⟨owner i % 17,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 22) :
    CatalogBankOK (r:=798) (b:=76) (M:=mass) (next:=next) (donor i) (2 : Fin 17) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 798 76 (mass (donor i)) (mass (next (donor i))) 47
    (mass (donor i)-(76-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 22) : (spec i).receiverStart = start 2 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 22) : next (donor i) ≠ 2 := by
  fin_cases i <;> decide +kernel

def catalogBankR2 (i : Fin 22) : CatalogBank roster next frameR2 (2 : Fin 17) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 2) (label_readback 2) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR2 : CatalogMiddle roster next frameR2 (2 : Fin 17) (Fin 31) (Fin 22) (Fin 53) where
  unit := unitBlockR2
  bank := catalogBankR2
  decode := middleDecode

private theorem bankCutoff (i : Fin 22) : (spec i).cutoff = coreWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankDonorStart (i : Fin 22) : (spec i).donorStart = start (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankSuccessorStart (i : Fin 22) : (spec i).successorStart = start (next (donor i)) := by
  fin_cases i <;> decide +kernel

private theorem tailIndexFits (i : Fin 22) : maskedTailNat i < tailWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem survivalCheck (i : Fin 22) :
    (spec i).survivors.all (fun k => decide (maskedTailNat i ≤ k)) = true := by
  fin_cases i <;> decide +kernel

private theorem maskPaint (i : Fin 22) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 2 := by
  fin_cases i <;> decide +kernel

def maskR2 (i : Fin 22) : CatalogMaskTrace (middleR2.bank i) coreWidth tailWidth ink where
  room := massOverlap (donor i) (next (donor i))
  fit := tailFit (donor i)
  cutoff := bankCutoff i
  frame_eq := rfl
  tail_cap := tailBound (donor i)
  donor_eq := catalog_frozen_donor roster (bankOKActual i) _ (label_readback (donor i)) (bankDonorStart i)
  successor_eq := catalog_frozen_successor roster (bankOKActual i) _ (label_readback (next (donor i)))
    (bankSuccessorStart i)
  tailIndex := ⟨maskedTailNat i,tailIndexFits i⟩
  survives := catalog_survivors_ge (middleR2.bank i) _ (survivalCheck i)
  paints := Fin.ext (maskPaint i)

private theorem mask_ordered_eval_check (i : Fin 22) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 53) (i : Fin 22) (h : middleR2.decode s = .inr i)
    (k : Fin (middleR2.bank i).spec.survivors.length) :
    (thirdData.labels s)[((middleR2.bank i).order (.inl (.inr k))).val]! =
      start (middleR2.bank i).donor + coreWidth (middleR2.bank i).donor
        + (maskR2 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (thirdLabels s)[((middleR2.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR2.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR2
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R2
