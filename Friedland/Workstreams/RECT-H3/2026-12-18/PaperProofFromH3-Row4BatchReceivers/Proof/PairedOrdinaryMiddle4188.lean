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

def midUnitSlots4 (i : Fin 28) : Fin 45 := (#[0,1,2,3,4,5,6,7,8,9,10,11,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33] : Array (Fin 45))[i.val]!
def bankSlots4 (i : Fin 17) : Fin 45 := (#[12,13,14,15,16,17,34,35,36,37,38,39,40,41,42,43,44] : Array (Fin 45))[i.val]!
def decodeMiddle4 (i : Fin 45) : Fin 28 ⊕ Fin 17 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inl 12,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inr 6,.inr 7,.inr 8,.inr 9,.inr 10,.inr 11,.inr 12,.inr 13,.inr 14,.inr 15,.inr 16] : Array (Fin 28 ⊕ Fin 17))[i.val]!

theorem middle4_slot_readback (i : Fin 45) :
    Sum.elim midUnitSlots4 bankSlots4 (decodeMiddle4 i)=i := by
  fin_cases i <;> decide +kernel

def unit4MiddleLabels (i : Fin 28) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,44]
  | 1 => [11,12,13,14,15,16,17,18,19,20,21,87,86,88,89,90,91,92,93,94,95,96,97,98,99,100,101,45]
  | 2 => [22,23,24,25,26,27,28,29,30,31,32,88,86,87,89,90,91,92,93,94,95,96,97,98,99,100,101,46]
  | 3 => [33,34,35,36,37,38,39,40,41,42,215,89,86,87,88,90,91,92,93,94,95,96,97,98,99,100,101,47]
  | 4 => [216,217,218,219,220,221,222,223,224,225,226,90,86,87,88,89,91,92,93,94,95,96,97,98,99,100,101,48]
  | 5 => [227,228,229,230,231,232,233,234,235,236,237,91,86,87,88,89,90,92,93,94,95,96,97,98,99,100,101,49]
  | 6 => [238,239,240,241,242,243,244,245,246,247,248,92,86,87,88,89,90,91,93,94,95,96,97,98,99,100,101,50]
  | 7 => [249,250,251,252,253,254,255,256,257,258,259,93,86,87,88,89,90,91,92,94,95,96,97,98,99,100,101,51]
  | 8 => [260,261,262,263,264,265,266,267,268,269,270,94,86,87,88,89,90,91,92,93,95,96,97,98,99,100,101,52]
  | 9 => [271,272,273,274,275,276,277,278,279,280,281,95,86,87,88,89,90,91,92,93,94,96,97,98,99,100,101,53]
  | 10 => [282,283,284,285,286,287,288,289,290,291,292,96,86,87,88,89,90,91,92,93,94,95,97,98,99,100,101,54]
  | 11 => [293,294,295,296,297,298,299,300,301,302,303,97,86,87,88,89,90,91,92,93,94,95,96,98,99,100,101,71]
  | 12 => [372,373,374,375,376,377,378,379,380,381,382,383,98,86,87,88,89,90,91,92,93,94,95,96,97,57,55,58]
  | 13 => [384,385,386,387,388,389,390,391,392,393,394,395,99,86,87,88,89,90,91,92,93,94,95,96,97,58,55,57]
  | 14 => [396,397,398,399,400,401,402,403,404,405,406,407,100,86,87,88,89,90,91,92,93,94,95,96,97,59,55,57]
  | 15 => [408,409,410,411,412,413,414,415,416,417,418,419,101,86,87,88,89,90,91,92,93,94,95,96,97,60,55,57]
  | 16 => [420,421,422,423,424,425,426,427,428,429,430,431,102,86,87,88,89,90,91,92,93,94,95,96,97,61,55,57]
  | 17 => [432,433,434,435,436,437,438,439,440,441,442,443,103,86,87,88,89,90,91,92,93,94,95,96,97,62,55,57]
  | 18 => [444,445,446,447,448,449,450,451,452,453,454,455,104,86,87,88,89,90,91,92,93,94,95,96,97,63,55,57]
  | 19 => [456,457,458,459,460,461,462,463,464,465,466,467,105,86,87,88,89,90,91,92,93,94,95,96,97,64,55,57]
  | 20 => [468,469,470,471,472,473,474,475,476,477,478,479,106,86,87,88,89,90,91,92,93,94,95,96,97,65,55,57]
  | 21 => [480,481,482,483,484,485,486,487,488,489,490,491,107,86,87,88,89,90,91,92,93,94,95,96,97,66,55,57]
  | 22 => [492,493,494,495,496,497,498,499,500,501,502,503,108,86,87,88,89,90,91,92,93,94,95,96,97,67,55,57]
  | 23 => [504,505,506,507,508,509,510,511,512,513,514,515,109,86,87,88,89,90,91,92,93,94,95,96,97,68,55,57]
  | 24 => [516,517,518,519,520,521,522,523,524,525,526,527,110,86,87,88,89,90,91,92,93,94,95,96,97,69,55,57]
  | 25 => [528,529,530,531,532,533,534,535,536,537,538,539,111,86,87,88,89,90,91,92,93,94,95,96,97,70,55,57]
  | 26 => [540,541,542,543,544,545,546,547,548,549,550,551,552,112,86,87,88,89,90,91,92,93,94,95,96,97,56,55]
  | 27 => [553,554,555,556,557,558,559,560,561,562,563,564,565,566,113,86,87,88,89,90,91,92,93,94,95,96,97,43]
  | _ => default

def bank4 (i : Fin 17) : BankSpec :=
  match i.val with
  | 0 => ⟨86,129,172,28,[28],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14],[304,305,306,307,308,309,310,311,312,313,314,72],[]⟩
  | 1 => ⟨86,129,172,28,[29,28],[1,2,3,4,5,6,7,8,9,10,11,12,13,14],[315,316,317,318,319,320,321,322,323,324,325,73],[]⟩
  | 2 => ⟨86,129,172,28,[30,28,29],[2,3,4,5,6,7,8,9,10,11,12,13,14],[326,327,328,329,330,331,332,333,334,335,336,74],[]⟩
  | 3 => ⟨86,129,172,28,[31,28,29,30],[3,4,5,6,7,8,9,10,11,12,13,14],[337,338,339,340,341,342,343,344,345,346,347,75],[]⟩
  | 4 => ⟨86,129,172,28,[32,28,29,30,31],[4,5,6,7,8,9,10,11,12,13,14],[348,349,350,351,352,353,354,355,356,357,358,359],[]⟩
  | 5 => ⟨86,129,172,28,[33,28,29,30,31,32],[5,6,7,8,9,10,11,12,13,14],[360,361,362,363,364,365,366,367,368,369,370,371],[]⟩
  | 6 => ⟨86,129,172,28,[38,28,29,30,31,32,33],[10,11,12,13,14],[567,568,569,570,571,572,573,574,575,576,577,578,55,56,57,58],[]⟩
  | 7 => ⟨43,86,172,28,[39,33,34,35,36,37,38],[11,12,13,14],[579,580,581,582,583,584,585,586,587],[39,28,29,30,31,32,33,38]⟩
  | 8 => ⟨43,86,172,28,[40,33,34,35,36,37,38,39],[12,13,14],[588,589,590,591,592,593,594,595,596],[40,28,29,30,31,32,33,38]⟩
  | 9 => ⟨43,86,172,28,[41,33,34,35,36,37,38,39,40],[13,14],[597,598,599,600,601,602,603,604,605],[41,28,29,30,31,32,33,38]⟩
  | 10 => ⟨43,86,172,28,[42,33,34,35,36,37,38,39,40,41],[14],[606,607,608,609,610,611,612,613,614],[42,28,29,30,31,32,33,38]⟩
  | 11 => ⟨43,86,172,28,[35,33,34],[7,8,9,10,11,12,13,14],[615,616,617,618,619,620,621,622,623,624],[34,28,29,30,31,32,33]⟩
  | 12 => ⟨43,86,172,28,[36,33,34,35],[8,9,10,11,12,13,14],[625,626,627,628,629,630,631,632,633,634],[35,28,29,30,31,32,33]⟩
  | 13 => ⟨43,86,172,28,[37,33,34,35,36],[9,10,11,12,13,14],[635,636,637,638,639,640,641,642,643,644],[36,28,29,30,31,32,33]⟩
  | 14 => ⟨43,86,172,28,[38,33,34,35,36,37],[10,11,12,13,14],[645,646,647,648,649,650,651,652,653,654],[37,28,29,30,31,32,33]⟩
  | 15 => ⟨43,86,172,28,[33],[5,6,7,8,9,10,11,12,13,14],[655,656,657,658,659,660,661,662,663,664,665,666,667,668,669,670,671],[]⟩
  | 16 => ⟨43,86,172,28,[34,33],[6,7,8,9,10,11,12,13,14],[672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def bank4ReceiptOrder (i : Fin 17) : List ℕ :=
  match i.val with
  | 0 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 1 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 2 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 3 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 4 => [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11]
  | 5 => [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11]
  | 6 => [12,13,14,15,16,17,18,19,20,21,22,23,0,1,2,3,4,5,6,7,8,9,10,11,24,25,26,27]
  | 7 => [17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  | 8 => [17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  | 9 => [17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  | 10 => [17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  | 11 => [17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  | 12 => [17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  | 13 => [17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  | 14 => [17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  | 15 => [17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  | 16 => [17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  | _ => default


def ownMiddle4 : Fin 43 ↪ Fin 689 := lab roster 4

theorem ownMiddle4_val (i : Fin 43) : (ownMiddle4 i).val=172+i.val := rfl

set_option maxHeartbeats 1500000 in
theorem unit4OK (i : Fin 28) : UnitListOK 689 172 43 28 (unit4MiddleLabels i) := by
  fin_cases i <;> constructor <;> decide +kernel

def midUnit4 : UnitBlock (I:=Fin 28) (b:=71) ownMiddle4 :=
  listedUnitBlock ownMiddle4 ownMiddle4_val unit4MiddleLabels unit4OK

def bank4Donor (i : Fin 17) : Fin 16 :=
  (#[2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] : Array (Fin 16))[i.val]!

abbrev bank4Owner (i : Fin 17) := mass (bank4Donor i)
abbrev bank4Succ (i : Fin 17) := mass (next (bank4Donor i))
abbrev bank4Free (i : Fin 17) := bank4Owner i - (71-bank4Succ i)

set_option maxHeartbeats 2000000 in
theorem bank4OK (i : Fin 17) : BankOK 689 71 (bank4Owner i) (bank4Succ i) 43
    (bank4Free i) (bank4 i) := by
  fin_cases i <;> constructor <;> decide +kernel

theorem bank4ReceiptSize (i : Fin 17) : (bank4ReceiptOrder i).length=28 := by
  fin_cases i <;> decide +kernel

theorem bank4ReceiptNodup (i : Fin 17) : (bank4ReceiptOrder i).Nodup := by
  fin_cases i <;> decide +kernel

theorem bank4ReceiptBound (i : Fin 17) :
    (bank4ReceiptOrder i).all (fun j => j<28)=true := by
  fin_cases i <;> decide +kernel

def bank4Order (i : Fin 17) : BankIndex (bank4 i) ≃ Fin 28 :=
  (bankEquiv (bank4OK i)).trans (receiptOrderEquiv (bank4ReceiptOrder i)
    (bank4ReceiptSize i) (bank4ReceiptNodup i) (bank4ReceiptBound i))

abbrev bank4S (i : Fin 17) := midFramesFor188 4 (next (bank4Donor i))

def bank4E (i : Fin 17) :
    Fin (71-bank4Succ i) ⊕ Fin (bank4Free i) ≃ Fin (bank4Owner i) :=
  finSumFinEquiv.trans (finCongr (bank4OK i).width)

theorem bank4Disj (i : Fin 17) :
    ∀ j k, outPart (bank4S i) j ≠ outPart (midFramesFor188 4 4) k :=
  midFramesFor188_disjoint 4 (next (bank4Donor i)) (by fin_cases i <;> decide +kernel)

theorem bank4_owner (i : Fin 17) :
    (frozenLabels (bank4OK i)).receiver=ownMiddle4 := by
  fin_cases i <;> rfl

theorem bank4_donor (i : Fin 17) :
    (frozenLabels (bank4OK i)).donor=lab roster (bank4Donor i) := by
  fin_cases i <;> rfl

theorem bank4_successor (i : Fin 17) :
    (frozenLabels (bank4OK i)).successor=lab roster (next (bank4Donor i)) := by
  fin_cases i <;> rfl

theorem bank4_core (i : Fin 17) :
    (bank4 i).cutoff=coreWidth (bank4Donor i) := by
  fin_cases i <;> rfl

abbrev middleD4 : Fin 43 ⊕ Fin 28 ≃ Fin 71 := midFramesFor188 4 4

def middleMatrix4 (i : Fin 45) :
    Matrix (Fin 28) (Fin 28) (MvPolynomial (RawVar 689 71) ℂ) :=
  Sum.elim (unitPoly midUnit4 middleD4)
    (fun j => bankMatrix (bank4OK j) (bank4S j) middleD4 (bank4E j)
      (bank4Order j)) (decodeMiddle4 i)

theorem middle4_local (i : Fin 45) :
    ∃ p : RawVar 689 71→ℂ, Function.Surjective
      (((middleMatrix4 i).map (eval p)).mulVec) := by
  cases h : decodeMiddle4 i with
  | inl j =>
    simpa only [middleMatrix4,h,Sum.elim_inl] using unitPoly_local midUnit4 middleD4 j
  | inr j =>
    obtain ⟨p,hp⟩ := bank_matrix_local (bank4OK j) (bank4S j) middleD4
      (bank4E j) (bank4Order j) (bank4Disj j)
    refine ⟨p,?_⟩
    rw [middleMatrix4,h,Sum.elim_inr, hp]
    exact fun v => ⟨v,Matrix.one_mulVec v⟩

def middleRows4 (x : RawVar 689 71 → ℂ) (s : Fin 45) (j : Fin 28) : Coords 71 :=
  Sum.elim (fun i => middleRaw x (midUnit4.labels i j))
    (fun i k => eval x (nestedRow (frozenLabels (bank4OK i))
      (bank4S i) (bank4E i)
      (unitsEmb (bank4OK i)) (survivorsEmb (bank4OK i)) (bank4 i).cutoff
      ((bank4Order i).symm j) k)) (decodeMiddle4 s)

theorem middleRows4_project (x : RawVar 689 71 → ℂ) (s : Fin 45) (j : Fin 28) :
    vecMul (middleRows4 x s j) (middleChart roster (midFramesFor188 4) x 4) =
      ((middleMatrix4 s).map (eval x)).col j := by
  rw [middleChart,middlePoly]
  cases hi : decodeMiddle4 s with
  | inl i =>
    simp only [middleRows4,middleMatrix4,hi,Sum.elim_inl]
    exact (unitPoly_col midUnit4 middleD4 i x j).symm
  | inr i =>
    simp only [middleRows4,middleMatrix4,hi,Sum.elim_inr]
    have hh := bank_column_readback (bank4OK i) (bank4S i) middleD4
      (bank4E i) (bank4Order i) x j
    dsimp only at hh
    rw [bank4_owner] at hh
    have hm : (markRows (b:=71) ownMiddle4).map (eval x) =
        labels (middleRaw x) ownMiddle4 := by
      funext i k
      change eval x (rawPoly (ownMiddle4 i) k) = x (ownMiddle4 i,k)
      simp only [rawPoly,eval_X]
    change vecMul _ ((polyHead (s:=43) (b:=71) middleD4 (markRows ownMiddle4)).map (eval x)) = _
    rw [eval_polyHead,hm]
    exact hh

#print axioms middle4_local
#print axioms middleRows4_project
end
end RectangularH3.SmallWide.Paired186.Ordinary
