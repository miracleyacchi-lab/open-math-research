import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import PilotA17B76C147R10Bank
import PairedInputA17B76C147RawR10
import SplitR2UnitMiddle171

namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R10
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R10
noncomputable section

def unitSeat (i : Fin 36) : Fin 53 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,25,26,27,28,29,30,31,32,33,34,35,36,37,39,41,42,43,44,45,46] : Array (Fin 53))[i.val]!
def bankSeat (i : Fin 17) : Fin 53 := (#[16,17,18,19,20,21,22,23,24,38,40,47,48,49,50,51,52] : Array (Fin 53))[i.val]!
def maskedTailNat (i : Fin 17) : ℕ := (#[0,1,2,3,4,5,6,7,8,16,17,11,12,13,14,15,16] : Array ℕ)[i.val]!
def middleDecode (s : Fin 53) : Fin 36 ⊕ Fin 17 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inl 15,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inr 9,.inl 29,.inr 10,.inl 30,.inl 31,.inl 32,.inl 33,.inl 34,.inl 35,.inr 11,.inr 12,.inr 13,.inr 14,.inr 15,.inr 16] : Array (Fin 36 ⊕ Fin 17))[s.val]!

theorem seat_readback (s : Fin 53) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 36) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,391,392,393,335]
  | 1 => [9,10,11,12,13,14,15,16,17,376,375,377,378,379,380,381,382,383,384,385,386,387,388,389,390,391,392,393,336]
  | 2 => [18,19,20,21,22,23,24,25,26,377,375,376,378,379,380,381,382,383,384,385,386,387,388,389,390,391,392,393,337]
  | 3 => [27,28,29,30,31,32,33,34,35,378,375,376,377,379,380,381,382,383,384,385,386,387,388,389,390,391,392,393,338]
  | 4 => [36,37,38,39,40,41,42,43,44,379,375,376,377,378,380,381,382,383,384,385,386,387,388,389,390,391,392,393,339]
  | 5 => [45,46,47,48,49,50,51,52,53,380,375,376,377,378,379,381,382,383,384,385,386,387,388,389,390,391,392,393,340]
  | 6 => [54,55,56,57,58,59,60,61,62,381,375,376,377,378,379,380,382,383,384,385,386,387,388,389,390,391,392,393,341]
  | 7 => [63,64,65,66,67,68,69,70,71,382,375,376,377,378,379,380,381,383,384,385,386,387,388,389,390,391,392,393,342]
  | 8 => [72,73,74,75,76,77,78,79,80,383,375,376,377,378,379,380,381,382,384,385,386,387,388,389,390,391,392,393,357]
  | 9 => [81,82,83,84,85,86,87,88,89,384,375,376,377,378,379,380,381,382,383,385,386,387,388,389,390,391,392,393,358]
  | 10 => [90,91,92,93,94,95,96,97,98,385,375,376,377,378,379,380,381,382,383,384,386,387,388,389,390,391,392,393,359]
  | 11 => [99,100,101,102,103,104,105,106,107,386,375,376,377,378,379,380,381,382,383,384,385,387,388,389,390,391,392,393,360]
  | 12 => [108,109,110,111,112,113,114,115,116,387,375,376,377,378,379,380,381,382,383,384,385,386,388,389,390,391,392,393,361]
  | 13 => [117,118,119,120,121,122,123,124,125,388,375,376,377,378,379,380,381,382,383,384,385,386,387,389,390,391,392,393,362]
  | 14 => [126,127,128,129,130,131,132,133,134,389,375,376,377,378,379,380,381,382,383,384,385,386,387,388,390,391,392,393,363]
  | 15 => [135,136,137,138,139,140,141,142,143,390,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,391,392,393,364]
  | 16 => [231,232,233,234,235,236,237,238,391,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,351,343,344,345]
  | 17 => [239,240,241,242,243,244,245,246,392,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,352,343,344,345]
  | 18 => [247,248,249,250,251,252,253,254,393,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,353,343,344,345]
  | 19 => [255,256,257,258,259,260,261,262,394,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,354,343,344,345]
  | 20 => [263,264,265,266,267,268,269,270,395,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,355,343,344,345]
  | 21 => [271,272,273,274,275,276,277,278,396,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,356,343,344,345]
  | 22 => [279,280,281,282,283,284,285,286,287,288,289,397,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,328]
  | 23 => [290,291,292,293,294,295,296,297,298,299,300,398,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,329]
  | 24 => [301,302,303,304,305,306,307,308,309,310,311,399,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,330]
  | 25 => [312,313,314,315,316,317,318,319,320,321,322,400,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,331]
  | 26 => [323,324,325,326,327,516,517,518,519,520,521,401,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,332]
  | 27 => [522,523,524,525,526,527,528,529,530,531,532,402,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,333]
  | 28 => [533,534,535,536,537,538,539,540,541,542,543,403,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,334]
  | 29 => [557,558,559,560,561,562,563,564,565,566,567,568,569,570,421,404,405,406,407,408,409,410,411,412,420,349,343,344,345]
  | 30 => [582,583,584,585,586,587,588,589,590,591,592,593,594,595,596,414,404,405,406,407,408,409,410,411,412,343,344,345,346]
  | 31 => [597,598,599,600,601,602,603,604,605,606,607,608,609,610,611,415,404,405,406,407,408,409,410,411,412,344,343,345,346]
  | 32 => [612,613,614,615,616,617,618,619,620,621,622,623,624,625,626,416,404,405,406,407,408,409,410,411,412,345,343,344,346]
  | 33 => [627,628,629,630,631,632,633,634,635,636,637,638,639,640,641,417,404,405,406,407,408,409,410,411,412,346,343,344,345]
  | 34 => [642,643,644,645,646,647,648,649,650,651,652,653,654,655,656,418,404,405,406,407,408,409,410,411,412,347,343,344,345]
  | 35 => [657,658,659,660,661,662,663,664,665,666,667,668,669,670,671,419,404,405,406,407,408,409,410,411,412,348,343,344,345]
  | _ => []


abbrev frameR10 : MidFrames 76 mass := catalogFrames massFits massOverlap (10 : Fin 17)

private theorem unitOK (i : Fin 36) : UnitListOK 798 (start 10) (mass 10) 29 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR10 : UnitBlock (I:=Fin 36) (b:=76) (lab roster (10 : Fin 17)) :=
  listedUnitBlock (lab roster 10) (label_readback 10) unitLabel unitOK

def donor (i : Fin 17) : Fin 17 :=
  ⟨owner i % 17,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 17) :
    CatalogBankOK (r:=798) (b:=76) (M:=mass) (next:=next) (donor i) (10 : Fin 17) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 798 76 (mass (donor i)) (mass (next (donor i))) 47
    (mass (donor i)-(76-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 17) : (spec i).receiverStart = start 10 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 17) : next (donor i) ≠ 10 := by
  fin_cases i <;> decide +kernel

def catalogBankR10 (i : Fin 17) : CatalogBank roster next frameR10 (10 : Fin 17) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 10) (label_readback 10) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR10 : CatalogMiddle roster next frameR10 (10 : Fin 17) (Fin 36) (Fin 17) (Fin 53) where
  unit := unitBlockR10
  bank := catalogBankR10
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

private theorem maskPaint (i : Fin 17) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 10 := by
  fin_cases i <;> decide +kernel

def maskR10 (i : Fin 17) : CatalogMaskTrace (middleR10.bank i) coreWidth tailWidth ink where
  room := massOverlap (donor i) (next (donor i))
  fit := tailFit (donor i)
  cutoff := bankCutoff i
  frame_eq := rfl
  tail_cap := tailBound (donor i)
  donor_eq := catalog_frozen_donor roster (bankOKActual i) _ (label_readback (donor i)) (bankDonorStart i)
  successor_eq := catalog_frozen_successor roster (bankOKActual i) _ (label_readback (next (donor i)))
    (bankSuccessorStart i)
  tailIndex := ⟨maskedTailNat i,tailIndexFits i⟩
  survives := catalog_survivors_ge (middleR10.bank i) _ (survivalCheck i)
  paints := Fin.ext (maskPaint i)

private theorem mask_ordered_eval_check (i : Fin 17) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 53) (i : Fin 17) (h : middleR10.decode s = .inr i)
    (k : Fin (middleR10.bank i).spec.survivors.length) :
    (thirdData.labels s)[((middleR10.bank i).order (.inl (.inr k))).val]! =
      start (middleR10.bank i).donor + coreWidth (middleR10.bank i).donor
        + (maskR10 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (thirdLabels s)[((middleR10.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR10.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR10
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R10
