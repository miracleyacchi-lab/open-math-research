import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import PilotA17B76C147R6Bank
import PairedInputA17B76C147RawR6
import SplitR2UnitMiddle171

namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R6
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R6
noncomputable section

def unitSeat (i : Fin 36) : Fin 53 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,28,29,30,31,32,33,34,35,36,37,38,39,41,42,43,44,45,46,52] : Array (Fin 53))[i.val]!
def bankSeat (i : Fin 17) : Fin 53 := (#[17,18,19,20,21,22,23,24,25,26,27,40,47,48,49,50,51] : Array (Fin 53))[i.val]!
def maskedTailNat (i : Fin 17) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,10,13,12,14,15,16,17] : Array ℕ)[i.val]!
def middleDecode (s : Fin 53) : Fin 36 ⊕ Fin 17 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inl 15,.inl 16,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inr 9,.inr 10,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inr 11,.inl 29,.inl 30,.inl 31,.inl 32,.inl 33,.inl 34,.inr 12,.inr 13,.inr 14,.inr 15,.inr 16,.inl 35] : Array (Fin 36 ⊕ Fin 17))[s.val]!

theorem seat_readback (s : Fin 53) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 36) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,147]
  | 1 => [9,10,11,12,13,14,15,16,17,188,187,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,148]
  | 2 => [18,19,20,21,22,23,24,25,26,189,187,188,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,149]
  | 3 => [27,28,29,30,31,32,33,34,35,190,187,188,189,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,150]
  | 4 => [36,37,38,39,40,41,42,43,44,191,187,188,189,190,192,193,194,195,196,197,198,199,200,201,202,203,204,205,151]
  | 5 => [45,46,47,48,49,50,51,52,53,192,187,188,189,190,191,193,194,195,196,197,198,199,200,201,202,203,204,205,152]
  | 6 => [54,55,56,57,58,59,60,61,62,193,187,188,189,190,191,192,194,195,196,197,198,199,200,201,202,203,204,205,153]
  | 7 => [63,64,65,66,67,68,69,70,71,194,187,188,189,190,191,192,193,195,196,197,198,199,200,201,202,203,204,205,154]
  | 8 => [72,73,74,75,76,77,78,79,80,195,187,188,189,190,191,192,193,194,196,197,198,199,200,201,202,203,204,205,155]
  | 9 => [81,82,83,84,85,86,87,88,89,196,187,188,189,190,191,192,193,194,195,197,198,199,200,201,202,203,204,205,156]
  | 10 => [90,91,92,93,94,95,96,97,98,197,187,188,189,190,191,192,193,194,195,196,198,199,200,201,202,203,204,205,169]
  | 11 => [99,100,101,102,103,104,105,106,107,198,187,188,189,190,191,192,193,194,195,196,197,199,200,201,202,203,204,205,170]
  | 12 => [108,109,110,111,112,113,114,115,116,199,187,188,189,190,191,192,193,194,195,196,197,198,200,201,202,203,204,205,171]
  | 13 => [117,118,119,120,121,122,123,124,125,200,187,188,189,190,191,192,193,194,195,196,197,198,199,201,202,203,204,205,172]
  | 14 => [126,127,128,129,130,131,132,133,134,201,187,188,189,190,191,192,193,194,195,196,197,198,199,200,202,203,204,205,173]
  | 15 => [135,136,137,138,139,328,329,330,331,202,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,203,204,205,174]
  | 16 => [332,333,334,335,336,337,338,339,340,203,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,204,205,175]
  | 17 => [446,447,448,449,450,451,452,453,454,204,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,165,157]
  | 18 => [455,456,457,458,459,460,461,462,463,205,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,166,157]
  | 19 => [464,465,466,467,468,469,470,471,472,206,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,167,157]
  | 20 => [473,474,475,476,477,478,479,480,481,207,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,168,157]
  | 21 => [482,483,484,485,486,487,488,489,490,208,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,182,181]
  | 22 => [491,492,493,494,495,496,497,498,499,500,209,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,140]
  | 23 => [501,502,503,504,505,506,507,508,509,510,210,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,141]
  | 24 => [511,512,513,514,515,516,517,518,519,520,211,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,142]
  | 25 => [521,522,523,524,525,526,527,528,529,530,212,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,143]
  | 26 => [531,532,533,534,535,536,537,538,539,540,213,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,144]
  | 27 => [541,542,543,544,545,546,547,548,549,550,214,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,145]
  | 28 => [551,552,553,554,555,556,557,558,559,560,215,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,146]
  | 29 => [571,572,573,574,575,576,577,578,579,580,581,582,583,584,230,216,217,218,219,220,221,222,223,224,225,226,229,160,157]
  | 30 => [585,586,587,588,589,590,591,592,593,594,595,596,597,598,231,216,217,218,219,220,221,222,223,224,225,226,229,161,157]
  | 31 => [599,600,601,602,603,604,605,606,607,608,609,610,611,612,232,216,217,218,219,220,221,222,223,224,225,226,229,162,157]
  | 32 => [613,614,615,616,617,618,619,620,621,622,623,624,625,626,233,216,217,218,219,220,221,222,223,224,225,226,229,163,157]
  | 33 => [627,628,629,630,631,632,633,634,635,636,637,638,639,640,641,227,216,217,218,219,220,221,222,223,224,225,226,158,157]
  | 34 => [642,643,644,645,646,647,648,649,650,651,652,653,654,655,656,228,216,217,218,219,220,221,222,223,224,225,226,159,157]
  | 35 => [771,772,773,774,775,776,777,778,779,780,781,782,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797,157,158]
  | _ => []


abbrev frameR6 : MidFrames 76 mass := catalogFrames massFits massOverlap (6 : Fin 17)

private theorem unitOK (i : Fin 36) : UnitListOK 798 (start 6) (mass 6) 29 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR6 : UnitBlock (I:=Fin 36) (b:=76) (lab roster (6 : Fin 17)) :=
  listedUnitBlock (lab roster 6) (label_readback 6) unitLabel unitOK

def donor (i : Fin 17) : Fin 17 :=
  ⟨owner i % 17,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 17) :
    CatalogBankOK (r:=798) (b:=76) (M:=mass) (next:=next) (donor i) (6 : Fin 17) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 798 76 (mass (donor i)) (mass (next (donor i))) 47
    (mass (donor i)-(76-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 17) : (spec i).receiverStart = start 6 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 17) : next (donor i) ≠ 6 := by
  fin_cases i <;> decide +kernel

def catalogBankR6 (i : Fin 17) : CatalogBank roster next frameR6 (6 : Fin 17) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 6) (label_readback 6) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR6 : CatalogMiddle roster next frameR6 (6 : Fin 17) (Fin 36) (Fin 17) (Fin 53) where
  unit := unitBlockR6
  bank := catalogBankR6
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

private theorem maskPaint (i : Fin 17) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 6 := by
  fin_cases i <;> decide +kernel

def maskR6 (i : Fin 17) : CatalogMaskTrace (middleR6.bank i) coreWidth tailWidth ink where
  room := massOverlap (donor i) (next (donor i))
  fit := tailFit (donor i)
  cutoff := bankCutoff i
  frame_eq := rfl
  tail_cap := tailBound (donor i)
  donor_eq := catalog_frozen_donor roster (bankOKActual i) _ (label_readback (donor i)) (bankDonorStart i)
  successor_eq := catalog_frozen_successor roster (bankOKActual i) _ (label_readback (next (donor i)))
    (bankSuccessorStart i)
  tailIndex := ⟨maskedTailNat i,tailIndexFits i⟩
  survives := catalog_survivors_ge (middleR6.bank i) _ (survivalCheck i)
  paints := Fin.ext (maskPaint i)

private theorem mask_ordered_eval_check (i : Fin 17) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 53) (i : Fin 17) (h : middleR6.decode s = .inr i)
    (k : Fin (middleR6.bank i).spec.survivors.length) :
    (thirdData.labels s)[((middleR6.bank i).order (.inl (.inr k))).val]! =
      start (middleR6.bank i).donor + coreWidth (middleR6.bank i).donor
        + (maskR6 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (thirdLabels s)[((middleR6.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR6.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR6
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R6
