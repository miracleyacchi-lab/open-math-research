import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import PilotA17B76C147R15Bank
import PairedInputA17B76C147RawR15
import SplitR2UnitMiddle171

namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R15
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R15
noncomputable section

def unitSeat (i : Fin 36) : Fin 53 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,45,46] : Array (Fin 53))[i.val]!
def bankSeat (i : Fin 17) : Fin 53 := (#[13,14,15,16,17,18,19,20,21,43,44,47,48,49,50,51,52] : Array (Fin 53))[i.val]!
def maskedTailNat (i : Fin 17) : ℕ := (#[0,1,2,3,4,5,6,7,12,14,15,8,9,10,11,12,13] : Array ℕ)[i.val]!
def middleDecode (s : Fin 53) : Fin 36 ⊕ Fin 17 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inl 29,.inl 30,.inl 31,.inl 32,.inl 33,.inr 9,.inr 10,.inl 34,.inl 35,.inr 11,.inr 12,.inr 13,.inr 14,.inr 15,.inr 16] : Array (Fin 36 ⊕ Fin 17))[s.val]!

theorem seat_readback (s : Fin 53) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 36) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,610,611,612,613,614,615,616,617,618,619,620,621,622,623,624,625,626,627,628,570]
  | 1 => [9,10,11,12,13,14,15,16,17,611,610,612,613,614,615,616,617,618,619,620,621,622,623,624,625,626,627,628,571]
  | 2 => [18,19,20,21,22,23,24,25,26,612,610,611,613,614,615,616,617,618,619,620,621,622,623,624,625,626,627,628,572]
  | 3 => [27,28,29,30,31,32,33,34,35,613,610,611,612,614,615,616,617,618,619,620,621,622,623,624,625,626,627,628,573]
  | 4 => [36,37,38,39,40,41,42,43,44,614,610,611,612,613,615,616,617,618,619,620,621,622,623,624,625,626,627,628,574]
  | 5 => [45,46,47,48,49,50,51,52,53,615,610,611,612,613,614,616,617,618,619,620,621,622,623,624,625,626,627,628,575]
  | 6 => [54,55,56,57,58,59,60,61,62,616,610,611,612,613,614,615,617,618,619,620,621,622,623,624,625,626,627,628,576]
  | 7 => [63,64,65,66,67,68,69,70,71,617,610,611,612,613,614,615,616,618,619,620,621,622,623,624,625,626,627,628,592]
  | 8 => [72,73,74,75,76,77,78,79,80,618,610,611,612,613,614,615,616,617,619,620,621,622,623,624,625,626,627,628,593]
  | 9 => [81,82,83,84,85,86,87,88,89,619,610,611,612,613,614,615,616,617,618,620,621,622,623,624,625,626,627,628,594]
  | 10 => [90,91,92,93,94,95,96,97,98,620,610,611,612,613,614,615,616,617,618,619,621,622,623,624,625,626,627,628,595]
  | 11 => [99,100,101,102,103,104,105,106,107,621,610,611,612,613,614,615,616,617,618,619,620,622,623,624,625,626,627,628,596]
  | 12 => [108,109,110,111,112,113,114,115,116,622,610,611,612,613,614,615,616,617,618,619,620,621,623,624,625,626,627,628,597]
  | 13 => [208,209,210,211,212,213,214,215,216,217,623,610,611,612,613,614,615,616,617,618,619,620,621,622,582,577,578,579,580]
  | 14 => [218,219,220,221,222,223,224,225,226,227,624,610,611,612,613,614,615,616,617,618,619,620,621,622,583,577,578,579,580]
  | 15 => [228,229,230,231,232,233,234,235,236,237,625,610,611,612,613,614,615,616,617,618,619,620,621,622,584,577,578,579,580]
  | 16 => [238,239,240,241,242,243,244,245,246,247,626,610,611,612,613,614,615,616,617,618,619,620,621,622,585,577,578,579,580]
  | 17 => [248,249,250,251,252,253,254,255,256,257,627,610,611,612,613,614,615,616,617,618,619,620,621,622,586,577,578,579,580]
  | 18 => [258,259,260,261,262,263,264,265,266,267,628,610,611,612,613,614,615,616,617,618,619,620,621,622,587,577,578,579,580]
  | 19 => [268,269,270,271,272,273,274,275,276,277,629,610,611,612,613,614,615,616,617,618,619,620,621,622,588,577,578,579,580]
  | 20 => [278,279,280,281,282,283,284,285,286,287,630,610,611,612,613,614,615,616,617,618,619,620,621,622,589,577,578,579,580]
  | 21 => [288,289,290,291,292,293,294,295,296,297,631,610,611,612,613,614,615,616,617,618,619,620,621,622,590,577,578,579,580]
  | 22 => [298,299,300,301,302,303,304,305,306,307,632,610,611,612,613,614,615,616,617,618,619,620,621,622,591,577,578,579,580]
  | 23 => [308,309,310,311,312,313,314,315,316,317,318,319,320,321,633,610,611,612,613,614,615,616,617,618,619,620,621,622,563]
  | 24 => [322,323,324,325,326,327,328,329,330,331,332,333,334,335,634,610,611,612,613,614,615,616,617,618,619,620,621,622,564]
  | 25 => [336,337,338,339,340,341,342,343,344,345,346,347,348,349,635,610,611,612,613,614,615,616,617,618,619,620,621,622,565]
  | 26 => [350,351,352,353,354,355,356,357,358,359,360,361,362,363,636,610,611,612,613,614,615,616,617,618,619,620,621,622,566]
  | 27 => [364,365,366,367,368,369,370,371,372,373,374,375,376,377,637,610,611,612,613,614,615,616,617,618,619,620,621,622,567]
  | 28 => [378,379,380,381,382,383,384,385,386,387,388,389,390,391,638,610,611,612,613,614,615,616,617,618,619,620,621,622,568]
  | 29 => [392,393,394,395,396,397,398,399,400,401,402,403,404,405,652,639,640,641,642,643,644,645,646,651,577,578,579,580,581]
  | 30 => [406,407,408,409,410,411,412,413,414,415,416,417,418,419,653,639,640,641,642,643,644,645,646,651,578,577,579,580,581]
  | 31 => [420,421,422,423,424,425,426,427,428,429,430,431,432,433,654,639,640,641,642,643,644,645,646,651,579,577,578,580,581]
  | 32 => [434,435,436,437,438,439,440,441,442,443,444,445,446,447,655,639,640,641,642,643,644,645,646,651,580,577,578,579,581]
  | 33 => [448,449,450,451,452,453,454,455,456,457,458,459,460,461,656,639,640,641,642,643,644,645,646,651,581,577,578,579,580]
  | 34 => [480,481,482,483,484,485,486,487,488,489,490,649,639,640,641,642,643,644,645,646,608,600,601,602,603,604,605,606,607]
  | 35 => [491,492,493,494,495,496,497,498,499,500,501,650,639,640,641,642,643,644,645,646,609,600,601,602,603,604,605,606,607]
  | _ => []


abbrev frameR15 : MidFrames 76 mass := catalogFrames massFits massOverlap (15 : Fin 17)

private theorem unitOK (i : Fin 36) : UnitListOK 798 (start 15) (mass 15) 29 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR15 : UnitBlock (I:=Fin 36) (b:=76) (lab roster (15 : Fin 17)) :=
  listedUnitBlock (lab roster 15) (label_readback 15) unitLabel unitOK

def donor (i : Fin 17) : Fin 17 :=
  ⟨owner i % 17,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 17) :
    CatalogBankOK (r:=798) (b:=76) (M:=mass) (next:=next) (donor i) (15 : Fin 17) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 798 76 (mass (donor i)) (mass (next (donor i))) 47
    (mass (donor i)-(76-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 17) : (spec i).receiverStart = start 15 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 17) : next (donor i) ≠ 15 := by
  fin_cases i <;> decide +kernel

def catalogBankR15 (i : Fin 17) : CatalogBank roster next frameR15 (15 : Fin 17) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 15) (label_readback 15) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR15 : CatalogMiddle roster next frameR15 (15 : Fin 17) (Fin 36) (Fin 17) (Fin 53) where
  unit := unitBlockR15
  bank := catalogBankR15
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

private theorem maskPaint (i : Fin 17) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 15 := by
  fin_cases i <;> decide +kernel

def maskR15 (i : Fin 17) : CatalogMaskTrace (middleR15.bank i) coreWidth tailWidth ink where
  room := massOverlap (donor i) (next (donor i))
  fit := tailFit (donor i)
  cutoff := bankCutoff i
  frame_eq := rfl
  tail_cap := tailBound (donor i)
  donor_eq := catalog_frozen_donor roster (bankOKActual i) _ (label_readback (donor i)) (bankDonorStart i)
  successor_eq := catalog_frozen_successor roster (bankOKActual i) _ (label_readback (next (donor i)))
    (bankSuccessorStart i)
  tailIndex := ⟨maskedTailNat i,tailIndexFits i⟩
  survives := catalog_survivors_ge (middleR15.bank i) _ (survivalCheck i)
  paints := Fin.ext (maskPaint i)

private theorem mask_ordered_eval_check (i : Fin 17) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 53) (i : Fin 17) (h : middleR15.decode s = .inr i)
    (k : Fin (middleR15.bank i).spec.survivors.length) :
    (thirdData.labels s)[((middleR15.bank i).order (.inl (.inr k))).val]! =
      start (middleR15.bank i).donor + coreWidth (middleR15.bank i).donor
        + (maskR15 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (thirdLabels s)[((middleR15.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR15.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR15
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R15
