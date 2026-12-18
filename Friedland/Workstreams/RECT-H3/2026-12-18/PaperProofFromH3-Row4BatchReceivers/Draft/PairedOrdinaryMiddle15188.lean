import PairedOrdinaryFrames188
import SplitOrdinaryReceiptOrder186
import SplitR2UnitMiddle171

namespace RectangularH3.SmallWide.Paired186.Ordinary
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split172 RectangularH3.SmallWide.Split186
noncomputable section

def midUnitSlots15 (i : Fin 34) : Fin 44 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,22,23,24,25,26,27,28,29,30,31,32,33,34,35,38,39,40,41,42,43] : Array (Fin 44))[i.val]!
def bankSlots15 (i : Fin 10) : Fin 44 := (#[14,15,16,17,18,19,20,21,36,37] : Array (Fin 44))[i.val]!
def decodeMiddle15 (i : Fin 44) : Fin 34 ⊕ Fin 10 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inr 8,.inr 9,.inl 28,.inl 29,.inl 30,.inl 31,.inl 32,.inl 33] : Array (Fin 34 ⊕ Fin 10))[i.val]!

theorem middle15_slot_readback (i : Fin 44) :
    Sum.elim midUnitSlots15 bankSlots15 (decodeMiddle15 i)=i := by
  fin_cases i <;> decide +kernel

def unit15MiddleLabels (i : Fin 34) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,559,560,561,562,563,564,565,566,567,568,569,570,571,572,573,574,538]
  | 1 => [10,11,12,13,14,15,16,17,18,19,560,559,561,562,563,564,565,566,567,568,569,570,571,572,573,574,539]
  | 2 => [20,21,22,23,24,25,26,27,28,29,561,559,560,562,563,564,565,566,567,568,569,570,571,572,573,574,540]
  | 3 => [30,31,32,33,34,35,36,37,38,39,562,559,560,561,563,564,565,566,567,568,569,570,571,572,573,574,541]
  | 4 => [40,41,42,43,44,45,46,47,48,49,563,559,560,561,562,564,565,566,567,568,569,570,571,572,573,574,542]
  | 5 => [50,51,52,53,54,55,56,57,58,59,564,559,560,561,562,563,565,566,567,568,569,570,571,572,573,574,543]
  | 6 => [60,61,62,63,64,65,66,67,68,69,565,559,560,561,562,563,564,566,567,568,569,570,571,572,573,574,544]
  | 7 => [70,71,72,73,74,75,76,77,78,79,566,559,560,561,562,563,564,565,567,568,569,570,571,572,573,574,545]
  | 8 => [80,81,82,83,84,85,86,87,88,89,567,559,560,561,562,563,564,565,566,568,569,570,571,572,573,574,546]
  | 9 => [90,91,92,93,94,95,96,97,98,99,568,559,560,561,562,563,564,565,566,567,569,570,571,572,573,574,547]
  | 10 => [100,101,102,103,104,105,106,107,108,109,569,559,560,561,562,563,564,565,566,567,568,570,571,572,573,574,548]
  | 11 => [110,111,112,113,114,115,116,117,118,119,570,559,560,561,562,563,564,565,566,567,568,569,571,572,573,574,549]
  | 12 => [120,121,122,123,124,125,126,127,128,129,571,559,560,561,562,563,564,565,566,567,568,569,570,572,573,574,550]
  | 13 => [130,131,132,133,134,135,136,137,138,139,572,559,560,561,562,563,564,565,566,567,568,569,570,571,573,574,551]
  | 14 => [221,222,223,224,225,226,227,228,229,230,231,573,559,560,561,562,563,564,565,566,567,568,569,570,571,572,523]
  | 15 => [232,233,234,235,236,237,238,239,240,241,242,574,559,560,561,562,563,564,565,566,567,568,569,570,571,572,524]
  | 16 => [243,244,245,246,247,248,249,250,251,252,253,575,559,560,561,562,563,564,565,566,567,568,569,570,571,572,525]
  | 17 => [254,255,256,257,258,259,260,261,262,263,264,576,559,560,561,562,563,564,565,566,567,568,569,570,571,572,526]
  | 18 => [265,266,267,268,269,270,271,272,273,274,275,577,559,560,561,562,563,564,565,566,567,568,569,570,571,572,527]
  | 19 => [276,277,278,279,280,281,282,283,284,285,286,578,559,560,561,562,563,564,565,566,567,568,569,570,571,572,528]
  | 20 => [287,288,289,290,291,292,293,294,295,296,297,579,559,560,561,562,563,564,565,566,567,568,569,570,571,572,529]
  | 21 => [298,299,300,301,302,303,304,305,306,307,308,580,559,560,561,562,563,564,565,566,567,568,569,570,571,572,530]
  | 22 => [309,310,311,312,313,314,315,316,317,318,319,581,559,560,561,562,563,564,565,566,567,568,569,570,571,572,531]
  | 23 => [320,321,322,323,324,325,326,327,328,329,330,582,559,560,561,562,563,564,565,566,567,568,569,570,571,572,532]
  | 24 => [331,332,333,334,335,336,337,338,339,340,341,583,559,560,561,562,563,564,565,566,567,568,569,570,571,572,533]
  | 25 => [342,343,344,345,346,347,348,349,350,351,352,584,559,560,561,562,563,564,565,566,567,568,569,570,571,572,534]
  | 26 => [353,354,355,356,357,358,359,360,361,362,363,585,559,560,561,562,563,564,565,566,567,568,569,570,571,572,535]
  | 27 => [364,365,366,367,368,369,370,371,372,373,374,586,559,560,561,562,563,564,565,566,567,568,569,570,571,572,536]
  | 28 => [401,402,403,404,405,406,407,408,409,410,411,412,413,414,415,416,597,587,588,589,590,591,592,593,594,596,518]
  | 29 => [417,418,419,420,421,422,423,424,425,426,427,428,429,430,431,432,598,587,588,589,590,591,592,593,594,596,519]
  | 30 => [433,434,435,436,437,438,439,440,441,442,443,444,445,446,447,448,599,587,588,589,590,591,592,593,594,596,520]
  | 31 => [449,450,451,452,453,454,455,456,457,458,459,460,461,462,463,464,600,587,588,589,590,591,592,593,594,596,521]
  | 32 => [465,466,467,468,469,470,471,472,473,474,475,476,477,478,479,480,481,595,587,588,589,590,591,592,593,594,517]
  | 33 => [482,483,484,485,486,487,488,489,490,491,492,493,494,495,496,497,498,499,500,501,502,503,504,505,506,507,516]
  | _ => default

def bank15 (i : Fin 10) : BankSpec :=
  match i.val with
  | 0 => ⟨559,602,645,28,[28],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14],[140,141,142,143,144,145,146,147,148,149,552],[]⟩
  | 1 => ⟨559,602,645,28,[29,28],[1,2,3,4,5,6,7,8,9,10,11,12,13,14],[150,151,152,153,154,155,156,157,158,159,553],[]⟩
  | 2 => ⟨559,602,645,28,[30,28,29],[2,3,4,5,6,7,8,9,10,11,12,13,14],[160,161,162,163,164,165,166,167,168,169,554],[]⟩
  | 3 => ⟨559,602,645,28,[31,28,29,30],[3,4,5,6,7,8,9,10,11,12,13,14],[170,171,172,173,174,175,176,177,178,179,555],[]⟩
  | 4 => ⟨559,602,645,28,[32,28,29,30,31],[4,5,6,7,8,9,10,11,12,13,14],[180,181,182,183,184,185,186,187,188,189,556],[]⟩
  | 5 => ⟨559,602,645,28,[33,28,29,30,31,32],[5,6,7,8,9,10,11,12,13,14],[190,191,192,193,194,195,196,197,198,199,557],[]⟩
  | 6 => ⟨559,602,645,28,[34,28,29,30,31,32,33],[6,7,8,9,10,11,12,13,14],[200,201,202,203,204,205,206,207,208,209,558],[]⟩
  | 7 => ⟨559,602,645,28,[35,28,29,30,31,32,33,34],[7,8,9,10,11,12,13,14],[210,211,212,213,214,215,216,217,218,219,220],[]⟩
  | 8 => ⟨559,602,645,28,[37,28,29,30,31,32,33,34,35],[9,10,11,12,13,14],[375,376,377,378,379,380,381,382,383,384,385,537],[]⟩
  | 9 => ⟨559,602,645,28,[42,28,29,30,31,32,33,34,35,37],[14],[386,387,388,389,390,391,392,393,394,395,396,397,398,399,400,522],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def bank15ReceiptOrder (i : Fin 10) : List ℕ :=
  match i.val with
  | 0 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,0,1,2,3,4,5,6,7,8,9,26]
  | 1 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,0,1,2,3,4,5,6,7,8,9,26]
  | 2 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,0,1,2,3,4,5,6,7,8,9,26]
  | 3 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,0,1,2,3,4,5,6,7,8,9,26]
  | 4 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,0,1,2,3,4,5,6,7,8,9,26]
  | 5 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,0,1,2,3,4,5,6,7,8,9,26]
  | 6 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,0,1,2,3,4,5,6,7,8,9,26]
  | 7 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10]
  | 8 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,0,1,2,3,4,5,6,7,8,9,10,26]
  | 9 => [15,16,17,18,19,20,21,22,23,24,25,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,26]
  | _ => default


def ownMiddle15 : Fin 44 ↪ Fin 689 := lab roster 15

theorem ownMiddle15_val (i : Fin 44) : (ownMiddle15 i).val=645+i.val := rfl

set_option maxHeartbeats 1500000 in
theorem unit15OK (i : Fin 34) : UnitListOK 689 645 44 27 (unit15MiddleLabels i) := by
  fin_cases i <;> constructor <;> decide +kernel

def midUnit15 : UnitBlock (I:=Fin 34) (b:=71) ownMiddle15 :=
  listedUnitBlock ownMiddle15 ownMiddle15_val unit15MiddleLabels unit15OK

def bank15Donor (i : Fin 10) : Fin 16 :=
  (#[13,13,13,13,13,13,13,13,13,13] : Array (Fin 16))[i.val]!

abbrev bank15Owner (i : Fin 10) := mass (bank15Donor i)
abbrev bank15Succ (i : Fin 10) := mass (next (bank15Donor i))
abbrev bank15Free (i : Fin 10) := bank15Owner i - (71-bank15Succ i)

set_option maxHeartbeats 2000000 in
theorem bank15OK (i : Fin 10) : BankOK 689 71 (bank15Owner i) (bank15Succ i) 44
    (bank15Free i) (bank15 i) := by
  fin_cases i <;> constructor <;> decide +kernel

theorem bank15ReceiptSize (i : Fin 10) : (bank15ReceiptOrder i).length=27 := by
  fin_cases i <;> decide +kernel

theorem bank15ReceiptNodup (i : Fin 10) : (bank15ReceiptOrder i).Nodup := by
  fin_cases i <;> decide +kernel

theorem bank15ReceiptBound (i : Fin 10) :
    (bank15ReceiptOrder i).all (fun j => j<27)=true := by
  fin_cases i <;> decide +kernel

def bank15Order (i : Fin 10) : BankIndex (bank15 i) ≃ Fin 27 :=
  (bankEquiv (bank15OK i)).trans (receiptOrderEquiv (bank15ReceiptOrder i)
    (bank15ReceiptSize i) (bank15ReceiptNodup i) (bank15ReceiptBound i))

abbrev bank15S (i : Fin 10) := midFramesFor188 15 (next (bank15Donor i))

def bank15E (i : Fin 10) :
    Fin (71-bank15Succ i) ⊕ Fin (bank15Free i) ≃ Fin (bank15Owner i) :=
  finSumFinEquiv.trans (finCongr (bank15OK i).width)

theorem bank15Disj (i : Fin 10) :
    ∀ j k, outPart (bank15S i) j ≠ outPart (midFramesFor188 15 15) k :=
  midFramesFor188_disjoint 15 (next (bank15Donor i)) (by fin_cases i <;> decide +kernel)

theorem bank15_owner (i : Fin 10) :
    (frozenLabels (bank15OK i)).receiver=ownMiddle15 := by
  fin_cases i <;> rfl

theorem bank15_donor (i : Fin 10) :
    (frozenLabels (bank15OK i)).donor=lab roster (bank15Donor i) := by
  fin_cases i <;> rfl

theorem bank15_successor (i : Fin 10) :
    (frozenLabels (bank15OK i)).successor=lab roster (next (bank15Donor i)) := by
  fin_cases i <;> rfl

theorem bank15_core (i : Fin 10) :
    (bank15 i).cutoff=coreWidth (bank15Donor i) := by
  fin_cases i <;> rfl

abbrev middleD15 : Fin 44 ⊕ Fin 27 ≃ Fin 71 := midFramesFor188 15 15

def middleMatrix15 (i : Fin 44) :
    Matrix (Fin 27) (Fin 27) (MvPolynomial (RawVar 689 71) ℂ) :=
  Sum.elim (unitPoly midUnit15 middleD15)
    (fun j => bankMatrix (bank15OK j) (bank15S j) middleD15 (bank15E j)
      (bank15Order j)) (decodeMiddle15 i)

theorem middle15_local (i : Fin 44) :
    ∃ p : RawVar 689 71→ℂ, Function.Surjective
      (((middleMatrix15 i).map (eval p)).mulVec) := by
  cases h : decodeMiddle15 i with
  | inl j =>
    simpa only [middleMatrix15,h,Sum.elim_inl] using unitPoly_local midUnit15 middleD15 j
  | inr j =>
    obtain ⟨p,hp⟩ := bank_matrix_local (bank15OK j) (bank15S j) middleD15
      (bank15E j) (bank15Order j) (bank15Disj j)
    refine ⟨p,?_⟩
    rw [middleMatrix15,h,Sum.elim_inr, hp]
    exact fun v => ⟨v,Matrix.one_mulVec v⟩

def middleRows15 (x : RawVar 689 71 → ℂ) (s : Fin 44) (j : Fin 27) : Coords 71 :=
  Sum.elim (fun i => middleRaw x (midUnit15.labels i j))
    (fun i k => eval x (nestedRow (frozenLabels (bank15OK i))
      (bank15S i) (bank15E i)
      (unitsEmb (bank15OK i)) (survivorsEmb (bank15OK i)) (bank15 i).cutoff
      ((bank15Order i).symm j) k)) (decodeMiddle15 s)

theorem middleRows15_project (x : RawVar 689 71 → ℂ) (s : Fin 44) (j : Fin 27) :
    vecMul (middleRows15 x s j) (middleChart roster (midFramesFor188 15) x 15) =
      ((middleMatrix15 s).map (eval x)).col j := by
  rw [middleChart,middlePoly]
  cases hi : decodeMiddle15 s with
  | inl i =>
    simp only [middleRows15,middleMatrix15,hi,Sum.elim_inl]
    exact (unitPoly_col midUnit15 middleD15 i x j).symm
  | inr i =>
    simp only [middleRows15,middleMatrix15,hi,Sum.elim_inr]
    have hh := bank_column_readback (bank15OK i) (bank15S i) middleD15
      (bank15E i) (bank15Order i) x j
    dsimp only at hh
    rw [bank15_owner] at hh
    have hm : (markRows (b:=71) ownMiddle15).map (eval x) =
        labels (middleRaw x) ownMiddle15 := by
      funext i k
      change eval x (rawPoly (ownMiddle15 i) k) = x (ownMiddle15 i,k)
      simp only [rawPoly,eval_X]
    change vecMul _ ((polyHead (s:=44) (b:=71) middleD15 (markRows ownMiddle15)).map (eval x)) = _
    rw [eval_polyHead,hm]
    exact hh

#print axioms middle15_local
#print axioms middleRows15_project
end
end RectangularH3.SmallWide.Paired186.Ordinary
