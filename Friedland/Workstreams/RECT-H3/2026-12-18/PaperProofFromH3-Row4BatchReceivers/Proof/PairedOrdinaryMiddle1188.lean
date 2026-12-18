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

def midUnitSlots1 (i : Fin 28) : Fin 45 := (#[0,1,2,3,4,5,6,7,8,9,10,11,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33] : Array (Fin 45))[i.val]!
def bankSlots1 (i : Fin 17) : Fin 45 := (#[12,13,14,15,16,17,34,35,36,37,38,39,40,41,42,43,44] : Array (Fin 45))[i.val]!
def decodeMiddle1 (i : Fin 45) : Fin 28 ⊕ Fin 17 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inl 12,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inr 6,.inr 7,.inr 8,.inr 9,.inr 10,.inr 11,.inr 12,.inr 13,.inr 14,.inr 15,.inr 16] : Array (Fin 28 ⊕ Fin 17))[i.val]!

theorem middle1_slot_readback (i : Fin 45) :
    Sum.elim midUnitSlots1 bankSlots1 (decodeMiddle1 i)=i := by
  fin_cases i <;> decide +kernel

def unit1MiddleLabels (i : Fin 28) : List ℕ :=
  match i.val with
  | 0 => [86,87,88,89,90,91,92,93,94,95,645,646,647,648,649,650,651,652,653,654,655,656,657,658,659,660,661,606]
  | 1 => [96,97,98,99,100,101,102,103,104,105,646,645,647,648,649,650,651,652,653,654,655,656,657,658,659,660,661,607]
  | 2 => [106,107,108,109,110,111,112,113,114,115,647,645,646,648,649,650,651,652,653,654,655,656,657,658,659,660,661,608]
  | 3 => [116,117,118,119,120,121,122,123,124,125,648,645,646,647,649,650,651,652,653,654,655,656,657,658,659,660,661,609]
  | 4 => [126,127,128,129,130,131,132,133,134,135,649,645,646,647,648,650,651,652,653,654,655,656,657,658,659,660,661,610]
  | 5 => [136,137,138,139,140,141,142,143,144,145,650,645,646,647,648,649,651,652,653,654,655,656,657,658,659,660,661,611]
  | 6 => [146,147,148,149,150,151,152,153,154,155,651,645,646,647,648,649,650,652,653,654,655,656,657,658,659,660,661,612]
  | 7 => [156,157,158,159,160,161,162,163,164,165,652,645,646,647,648,649,650,651,653,654,655,656,657,658,659,660,661,613]
  | 8 => [166,167,168,169,170,171,172,173,174,175,653,645,646,647,648,649,650,651,652,654,655,656,657,658,659,660,661,614]
  | 9 => [176,177,178,179,180,181,182,183,184,185,654,645,646,647,648,649,650,651,652,653,655,656,657,658,659,660,661,629]
  | 10 => [186,187,188,189,190,191,192,193,194,195,655,645,646,647,648,649,650,651,652,653,654,656,657,658,659,660,661,630]
  | 11 => [196,197,198,199,200,201,202,203,204,205,656,645,646,647,648,649,650,651,652,653,654,655,657,658,659,660,661,631]
  | 12 => [268,269,270,271,272,273,274,275,276,277,278,279,657,645,646,647,648,649,650,651,652,653,654,655,656,618,615,617]
  | 13 => [280,281,282,283,284,285,286,287,288,289,290,291,658,645,646,647,648,649,650,651,652,653,654,655,656,619,615,617]
  | 14 => [292,293,294,295,296,297,298,299,300,301,302,303,659,645,646,647,648,649,650,651,652,653,654,655,656,620,615,617]
  | 15 => [304,305,306,307,308,309,310,311,312,313,314,315,660,645,646,647,648,649,650,651,652,653,654,655,656,621,615,617]
  | 16 => [316,317,318,319,320,321,322,323,324,325,326,327,661,645,646,647,648,649,650,651,652,653,654,655,656,622,615,617]
  | 17 => [328,329,330,331,332,333,334,335,336,337,338,339,662,645,646,647,648,649,650,651,652,653,654,655,656,623,615,617]
  | 18 => [340,341,342,343,344,345,346,347,348,349,350,351,663,645,646,647,648,649,650,651,652,653,654,655,656,624,615,617]
  | 19 => [352,353,354,355,356,357,358,359,360,361,362,363,664,645,646,647,648,649,650,651,652,653,654,655,656,625,615,617]
  | 20 => [364,365,366,367,368,369,370,371,372,373,374,375,665,645,646,647,648,649,650,651,652,653,654,655,656,626,615,617]
  | 21 => [376,377,378,379,380,381,382,383,384,385,386,387,666,645,646,647,648,649,650,651,652,653,654,655,656,627,615,617]
  | 22 => [388,389,390,391,392,393,394,395,396,397,398,399,667,645,646,647,648,649,650,651,652,653,654,655,656,628,615,617]
  | 23 => [400,401,402,403,404,405,406,407,408,409,410,411,412,668,645,646,647,648,649,650,651,652,653,654,655,656,616,615]
  | 24 => [413,414,415,416,417,418,419,420,421,422,423,424,425,426,669,645,646,647,648,649,650,651,652,653,654,655,656,602]
  | 25 => [427,428,429,430,431,432,433,434,435,436,437,438,439,440,670,645,646,647,648,649,650,651,652,653,654,655,656,603]
  | 26 => [441,442,443,444,445,446,447,448,449,450,451,452,453,454,671,645,646,647,648,649,650,651,652,653,654,655,656,604]
  | 27 => [455,456,457,458,459,460,461,462,463,464,465,466,467,468,672,645,646,647,648,649,650,651,652,653,654,655,656,605]
  | _ => default

def bank1 (i : Fin 17) : BankSpec :=
  match i.val with
  | 0 => ⟨645,0,43,28,[28],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[206,207,208,209,210,211,212,213,214,215,632],[]⟩
  | 1 => ⟨645,0,43,28,[29,28],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[216,217,218,219,220,221,222,223,224,225,633],[]⟩
  | 2 => ⟨645,0,43,28,[30,28,29],[2,3,4,5,6,7,8,9,10,11,12,13,14,15],[226,227,228,229,230,231,232,233,234,235,634],[]⟩
  | 3 => ⟨645,0,43,28,[31,28,29,30],[3,4,5,6,7,8,9,10,11,12,13,14,15],[236,237,238,239,240,241,242,243,244,245,635],[]⟩
  | 4 => ⟨645,0,43,28,[32,28,29,30,31],[4,5,6,7,8,9,10,11,12,13,14,15],[246,247,248,249,250,251,252,253,254,255,256],[]⟩
  | 5 => ⟨645,0,43,28,[33,28,29,30,31,32],[5,6,7,8,9,10,11,12,13,14,15],[257,258,259,260,261,262,263,264,265,266,267],[]⟩
  | 6 => ⟨645,0,43,28,[40,28,29,30,31,32,33],[12,13,14,15],[469,470,471,472,473,474,475,476,477,478,479,480,481,482,617,615,618],[]⟩
  | 7 => ⟨645,0,43,28,[43,28,29,30,31,32,33,40],[15],[483,484,485,486,487,488,489,490,491,492,493,494,495,496,497,615,616,617,618],[]⟩
  | 8 => ⟨602,645,43,27,[41,34,35,36,37,38,39,40],[14,15],[498,499,500,501,502,503,504,505,506,507],[41,28,29,30,31,32,33,40]⟩
  | 9 => ⟨602,645,43,27,[42,34,35,36,37,38,39,40,41],[15],[508,509,510,511,512,513,514,515,516,517],[42,28,29,30,31,32,33,40]⟩
  | 10 => ⟨602,645,43,27,[35,34],[8,9,10,11,12,13,14,15],[518,519,520,521,522,523,524,525,526,527,528],[34,28,29,30,31,32,33]⟩
  | 11 => ⟨602,645,43,27,[36,34,35],[9,10,11,12,13,14,15],[529,530,531,532,533,534,535,536,537,538,539],[35,28,29,30,31,32,33]⟩
  | 12 => ⟨602,645,43,27,[37,34,35,36],[10,11,12,13,14,15],[540,541,542,543,544,545,546,547,548,549,550],[36,28,29,30,31,32,33]⟩
  | 13 => ⟨602,645,43,27,[38,34,35,36,37],[11,12,13,14,15],[551,552,553,554,555,556,557,558,559,560,561],[37,28,29,30,31,32,33]⟩
  | 14 => ⟨602,645,43,27,[39,34,35,36,37,38],[12,13,14,15],[562,563,564,565,566,567,568,569,570,571,572],[38,28,29,30,31,32,33]⟩
  | 15 => ⟨602,645,43,27,[40,34,35,36,37,38,39],[13,14,15],[573,574,575,576,577,578,579,580,581,582,583],[39,28,29,30,31,32,33]⟩
  | 16 => ⟨602,645,43,27,[34],[7,8,9,10,11,12,13,14,15],[584,585,586,587,588,589,590,591,592,593,594,595,596,597,598,599,600,601],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def bank1ReceiptOrder (i : Fin 17) : List ℕ :=
  match i.val with
  | 0 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,27]
  | 1 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,27]
  | 2 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,27]
  | 3 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,27]
  | 4 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10]
  | 5 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10]
  | 6 => [14,15,16,17,18,19,20,21,22,23,24,0,1,2,3,4,5,6,7,8,9,10,11,12,13,25,26,27]
  | 7 => [15,16,17,18,19,20,21,22,23,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,24,25,26,27]
  | 8 => [18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
  | 9 => [18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
  | 10 => [18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
  | 11 => [18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
  | 12 => [18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
  | 13 => [18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
  | 14 => [18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
  | 15 => [18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
  | 16 => [18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
  | _ => default


def ownMiddle1 : Fin 43 ↪ Fin 689 := lab roster 1

theorem ownMiddle1_val (i : Fin 43) : (ownMiddle1 i).val=43+i.val := rfl

set_option maxHeartbeats 1500000 in
theorem unit1OK (i : Fin 28) : UnitListOK 689 43 43 28 (unit1MiddleLabels i) := by
  fin_cases i <;> constructor <;> decide +kernel

def midUnit1 : UnitBlock (I:=Fin 28) (b:=71) ownMiddle1 :=
  listedUnitBlock ownMiddle1 ownMiddle1_val unit1MiddleLabels unit1OK

def bank1Donor (i : Fin 17) : Fin 16 :=
  (#[15,15,15,15,15,15,15,15,14,14,14,14,14,14,14,14,14] : Array (Fin 16))[i.val]!

abbrev bank1Owner (i : Fin 17) := mass (bank1Donor i)
abbrev bank1Succ (i : Fin 17) := mass (next (bank1Donor i))
abbrev bank1Free (i : Fin 17) := bank1Owner i - (71-bank1Succ i)

set_option maxHeartbeats 2000000 in
theorem bank1OK (i : Fin 17) : BankOK 689 71 (bank1Owner i) (bank1Succ i) 43
    (bank1Free i) (bank1 i) := by
  fin_cases i <;> constructor <;> decide +kernel

theorem bank1ReceiptSize (i : Fin 17) : (bank1ReceiptOrder i).length=28 := by
  fin_cases i <;> decide +kernel

theorem bank1ReceiptNodup (i : Fin 17) : (bank1ReceiptOrder i).Nodup := by
  fin_cases i <;> decide +kernel

theorem bank1ReceiptBound (i : Fin 17) :
    (bank1ReceiptOrder i).all (fun j => j<28)=true := by
  fin_cases i <;> decide +kernel

def bank1Order (i : Fin 17) : BankIndex (bank1 i) ≃ Fin 28 :=
  (bankEquiv (bank1OK i)).trans (receiptOrderEquiv (bank1ReceiptOrder i)
    (bank1ReceiptSize i) (bank1ReceiptNodup i) (bank1ReceiptBound i))

abbrev bank1S (i : Fin 17) := midFramesFor188 1 (next (bank1Donor i))

def bank1E (i : Fin 17) :
    Fin (71-bank1Succ i) ⊕ Fin (bank1Free i) ≃ Fin (bank1Owner i) :=
  finSumFinEquiv.trans (finCongr (bank1OK i).width)

theorem bank1Disj (i : Fin 17) :
    ∀ j k, outPart (bank1S i) j ≠ outPart (midFramesFor188 1 1) k :=
  midFramesFor188_disjoint 1 (next (bank1Donor i)) (by fin_cases i <;> decide +kernel)

theorem bank1_owner (i : Fin 17) :
    (frozenLabels (bank1OK i)).receiver=ownMiddle1 := by
  fin_cases i <;> rfl

theorem bank1_donor (i : Fin 17) :
    (frozenLabels (bank1OK i)).donor=lab roster (bank1Donor i) := by
  fin_cases i <;> rfl

theorem bank1_successor (i : Fin 17) :
    (frozenLabels (bank1OK i)).successor=lab roster (next (bank1Donor i)) := by
  fin_cases i <;> rfl

theorem bank1_core (i : Fin 17) :
    (bank1 i).cutoff=coreWidth (bank1Donor i) := by
  fin_cases i <;> rfl

abbrev middleD1 : Fin 43 ⊕ Fin 28 ≃ Fin 71 := midFramesFor188 1 1

def middleMatrix1 (i : Fin 45) :
    Matrix (Fin 28) (Fin 28) (MvPolynomial (RawVar 689 71) ℂ) :=
  Sum.elim (unitPoly midUnit1 middleD1)
    (fun j => bankMatrix (bank1OK j) (bank1S j) middleD1 (bank1E j)
      (bank1Order j)) (decodeMiddle1 i)

theorem middle1_local (i : Fin 45) :
    ∃ p : RawVar 689 71→ℂ, Function.Surjective
      (((middleMatrix1 i).map (eval p)).mulVec) := by
  cases h : decodeMiddle1 i with
  | inl j =>
    simpa only [middleMatrix1,h,Sum.elim_inl] using unitPoly_local midUnit1 middleD1 j
  | inr j =>
    obtain ⟨p,hp⟩ := bank_matrix_local (bank1OK j) (bank1S j) middleD1
      (bank1E j) (bank1Order j) (bank1Disj j)
    refine ⟨p,?_⟩
    rw [middleMatrix1,h,Sum.elim_inr, hp]
    exact fun v => ⟨v,Matrix.one_mulVec v⟩

def middleRows1 (x : RawVar 689 71 → ℂ) (s : Fin 45) (j : Fin 28) : Coords 71 :=
  Sum.elim (fun i => middleRaw x (midUnit1.labels i j))
    (fun i k => eval x (nestedRow (frozenLabels (bank1OK i))
      (bank1S i) (bank1E i)
      (unitsEmb (bank1OK i)) (survivorsEmb (bank1OK i)) (bank1 i).cutoff
      ((bank1Order i).symm j) k)) (decodeMiddle1 s)

theorem middleRows1_project (x : RawVar 689 71 → ℂ) (s : Fin 45) (j : Fin 28) :
    vecMul (middleRows1 x s j) (middleChart roster (midFramesFor188 1) x 1) =
      ((middleMatrix1 s).map (eval x)).col j := by
  rw [middleChart,middlePoly]
  cases hi : decodeMiddle1 s with
  | inl i =>
    simp only [middleRows1,middleMatrix1,hi,Sum.elim_inl]
    exact (unitPoly_col midUnit1 middleD1 i x j).symm
  | inr i =>
    simp only [middleRows1,middleMatrix1,hi,Sum.elim_inr]
    have hh := bank_column_readback (bank1OK i) (bank1S i) middleD1
      (bank1E i) (bank1Order i) x j
    dsimp only at hh
    rw [bank1_owner] at hh
    have hm : (markRows (b:=71) ownMiddle1).map (eval x) =
        labels (middleRaw x) ownMiddle1 := by
      funext i k
      change eval x (rawPoly (ownMiddle1 i) k) = x (ownMiddle1 i,k)
      simp only [rawPoly,eval_X]
    change vecMul _ ((polyHead (s:=43) (b:=71) middleD1 (markRows ownMiddle1)).map (eval x)) = _
    rw [eval_polyHead,hm]
    exact hh

#print axioms middle1_local
#print axioms middleRows1_project
end
end RectangularH3.SmallWide.Paired186.Ordinary
