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

def midUnitSlots3 (i : Fin 32) : Fin 45 := (#[0,1,2,3,4,5,6,7,8,9,10,11,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,39,40,41,42] : Array (Fin 45))[i.val]!
def bankSlots3 (i : Fin 13) : Fin 45 := (#[12,13,14,15,16,33,34,35,36,37,38,43,44] : Array (Fin 45))[i.val]!
def decodeMiddle3 (i : Fin 45) : Fin 32 ⊕ Fin 13 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inl 12,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inr 5,.inr 6,.inr 7,.inr 8,.inr 9,.inr 10,.inl 28,.inl 29,.inl 30,.inl 31,.inr 11,.inr 12] : Array (Fin 32 ⊕ Fin 13))[i.val]!

theorem middle3_slot_readback (i : Fin 45) :
    Sum.elim midUnitSlots3 bankSlots3 (decodeMiddle3 i)=i := by
  fin_cases i <;> decide +kernel

def unit3MiddleLabels (i : Fin 32) : List ℕ :=
  match i.val with
  | 0 => [172,173,174,175,176,177,178,179,180,181,182,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,2]
  | 1 => [183,184,185,186,187,188,189,190,191,192,193,44,43,45,46,47,48,49,50,51,52,53,54,55,56,57,58,3]
  | 2 => [194,195,196,197,198,199,200,201,202,203,204,45,43,44,46,47,48,49,50,51,52,53,54,55,56,57,58,4]
  | 3 => [205,206,207,208,209,210,211,212,213,214,215,46,43,44,45,47,48,49,50,51,52,53,54,55,56,57,58,5]
  | 4 => [216,217,218,219,220,221,222,223,224,225,226,47,43,44,45,46,48,49,50,51,52,53,54,55,56,57,58,6]
  | 5 => [227,228,229,230,231,232,233,234,235,236,237,48,43,44,45,46,47,49,50,51,52,53,54,55,56,57,58,7]
  | 6 => [238,239,240,241,242,243,244,245,246,247,248,49,43,44,45,46,47,48,50,51,52,53,54,55,56,57,58,8]
  | 7 => [249,250,251,252,253,254,255,256,257,258,259,50,43,44,45,46,47,48,49,51,52,53,54,55,56,57,58,9]
  | 8 => [260,261,262,263,264,265,266,267,268,269,270,51,43,44,45,46,47,48,49,50,52,53,54,55,56,57,58,10]
  | 9 => [271,272,273,274,275,276,277,278,279,280,281,52,43,44,45,46,47,48,49,50,51,53,54,55,56,57,58,11]
  | 10 => [282,283,284,285,286,287,288,289,290,291,292,53,43,44,45,46,47,48,49,50,51,52,54,55,56,57,58,28]
  | 11 => [293,294,295,296,297,298,299,300,301,302,303,54,43,44,45,46,47,48,49,50,51,52,53,55,56,57,58,29]
  | 12 => [361,362,363,364,365,366,367,368,369,370,371,372,56,43,44,45,46,47,48,49,50,51,52,53,54,57,58,1]
  | 13 => [373,374,375,376,377,378,379,380,381,382,57,43,44,45,46,47,48,49,50,51,52,53,54,56,15,12,13,14]
  | 14 => [383,384,385,386,387,388,389,390,391,392,58,43,44,45,46,47,48,49,50,51,52,53,54,56,16,12,13,14]
  | 15 => [393,394,395,396,397,398,399,400,401,402,59,43,44,45,46,47,48,49,50,51,52,53,54,56,17,12,13,14]
  | 16 => [403,404,405,406,407,408,409,410,411,412,60,43,44,45,46,47,48,49,50,51,52,53,54,56,18,12,13,14]
  | 17 => [413,414,415,416,417,418,419,420,421,422,61,43,44,45,46,47,48,49,50,51,52,53,54,56,19,12,13,14]
  | 18 => [423,424,425,426,427,428,429,430,431,432,62,43,44,45,46,47,48,49,50,51,52,53,54,56,20,12,13,14]
  | 19 => [433,434,435,436,437,438,439,440,441,442,63,43,44,45,46,47,48,49,50,51,52,53,54,56,21,12,13,14]
  | 20 => [443,444,445,446,447,448,449,450,451,452,64,43,44,45,46,47,48,49,50,51,52,53,54,56,22,12,13,14]
  | 21 => [453,454,455,456,457,458,459,460,461,462,65,43,44,45,46,47,48,49,50,51,52,53,54,56,23,12,13,14]
  | 22 => [463,464,465,466,467,468,469,470,471,472,66,43,44,45,46,47,48,49,50,51,52,53,54,56,24,12,13,14]
  | 23 => [473,474,475,476,477,478,479,480,481,482,67,43,44,45,46,47,48,49,50,51,52,53,54,56,25,12,13,14]
  | 24 => [483,484,485,486,487,488,489,490,491,492,68,43,44,45,46,47,48,49,50,51,52,53,54,56,26,12,13,14]
  | 25 => [493,494,495,496,497,498,499,500,501,502,69,43,44,45,46,47,48,49,50,51,52,53,54,56,27,12,13,14]
  | 26 => [503,504,505,506,507,508,509,510,511,512,513,514,515,70,43,44,45,46,47,48,49,50,51,52,53,54,56,0]
  | 27 => [516,517,518,519,520,521,522,523,524,525,526,55,43,44,45,46,47,48,49,50,51,52,53,54,14,12,13,15]
  | 28 => [593,594,595,596,597,598,599,600,601,602,603,604,605,82,71,72,73,74,75,41,33,34,35,36,37,38,39,40]
  | 29 => [606,607,608,609,610,611,612,613,614,615,616,617,618,83,71,72,73,74,75,42,33,34,35,36,37,38,39,40]
  | 30 => [619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,84,71,72,73,74,75,12,13,14,15]
  | 31 => [637,638,639,640,641,642,643,644,645,646,647,648,649,650,651,652,653,654,85,71,72,73,74,75,13,12,14,15]
  | _ => default

def bank3 (i : Fin 13) : BankSpec :=
  match i.val with
  | 0 => ⟨43,86,129,28,[28],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14],[304,305,306,307,308,309,310,311,312,313,314,30],[]⟩
  | 1 => ⟨43,86,129,28,[29,28],[1,2,3,4,5,6,7,8,9,10,11,12,13,14],[315,316,317,318,319,320,321,322,323,324,325,31],[]⟩
  | 2 => ⟨43,86,129,28,[30,28,29],[2,3,4,5,6,7,8,9,10,11,12,13,14],[326,327,328,329,330,331,332,333,334,335,336,32],[]⟩
  | 3 => ⟨43,86,129,28,[31,28,29,30],[3,4,5,6,7,8,9,10,11,12,13,14],[337,338,339,340,341,342,343,344,345,346,347,348],[]⟩
  | 4 => ⟨43,86,129,28,[32,28,29,30,31],[4,5,6,7,8,9,10,11,12,13,14],[349,350,351,352,353,354,355,356,357,358,359,360],[]⟩
  | 5 => ⟨0,43,129,28,[35,33,34],[7,8,9,10,11,12,13,14],[527,528,529,530,531,532,533,534,535,536,537],[33,28,29,30,31,32]⟩
  | 6 => ⟨0,43,129,28,[36,33,34,35],[8,9,10,11,12,13,14],[538,539,540,541,542,543,544,545,546,547,548],[34,28,29,30,31,32]⟩
  | 7 => ⟨0,43,129,28,[37,33,34,35,36],[9,10,11,12,13,14],[549,550,551,552,553,554,555,556,557,558,559],[35,28,29,30,31,32]⟩
  | 8 => ⟨0,43,129,28,[38,33,34,35,36,37],[10,11,12,13,14],[560,561,562,563,564,565,566,567,568,569,570],[36,28,29,30,31,32]⟩
  | 9 => ⟨0,43,129,28,[39,33,34,35,36,37,38],[11,12,13,14],[571,572,573,574,575,576,577,578,579,580,581],[37,28,29,30,31,32]⟩
  | 10 => ⟨0,43,129,28,[40,33,34,35,36,37,38,39],[12,13,14],[582,583,584,585,586,587,588,589,590,591,592],[38,28,29,30,31,32]⟩
  | 11 => ⟨0,43,129,28,[33],[5,6,7,8,9,10,11,12,13,14],[655,656,657,658,659,660,661,662,663,664,665,666,667,668,669,670,671],[]⟩
  | 12 => ⟨0,43,129,28,[34,33],[6,7,8,9,10,11,12,13,14],[672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def bank3ReceiptOrder (i : Fin 13) : List ℕ :=
  match i.val with
  | 0 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 1 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 2 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 3 => [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11]
  | 4 => [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11]
  | 5 => [17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  | 6 => [17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  | 7 => [17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  | 8 => [17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  | 9 => [17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  | 10 => [17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  | 11 => [17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  | 12 => [17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  | _ => default


def ownMiddle3 : Fin 43 ↪ Fin 689 := lab roster 3

theorem ownMiddle3_val (i : Fin 43) : (ownMiddle3 i).val=129+i.val := rfl

set_option maxHeartbeats 1500000 in
theorem unit3OK (i : Fin 32) : UnitListOK 689 129 43 28 (unit3MiddleLabels i) := by
  fin_cases i <;> constructor <;> decide +kernel

def midUnit3 : UnitBlock (I:=Fin 32) (b:=71) ownMiddle3 :=
  listedUnitBlock ownMiddle3 ownMiddle3_val unit3MiddleLabels unit3OK

def bank3Donor (i : Fin 13) : Fin 16 :=
  (#[1,1,1,1,1,0,0,0,0,0,0,0,0] : Array (Fin 16))[i.val]!

abbrev bank3Owner (i : Fin 13) := mass (bank3Donor i)
abbrev bank3Succ (i : Fin 13) := mass (next (bank3Donor i))
abbrev bank3Free (i : Fin 13) := bank3Owner i - (71-bank3Succ i)

set_option maxHeartbeats 2000000 in
theorem bank3OK (i : Fin 13) : BankOK 689 71 (bank3Owner i) (bank3Succ i) 43
    (bank3Free i) (bank3 i) := by
  fin_cases i <;> constructor <;> decide +kernel

theorem bank3ReceiptSize (i : Fin 13) : (bank3ReceiptOrder i).length=28 := by
  fin_cases i <;> decide +kernel

theorem bank3ReceiptNodup (i : Fin 13) : (bank3ReceiptOrder i).Nodup := by
  fin_cases i <;> decide +kernel

theorem bank3ReceiptBound (i : Fin 13) :
    (bank3ReceiptOrder i).all (fun j => j<28)=true := by
  fin_cases i <;> decide +kernel

def bank3Order (i : Fin 13) : BankIndex (bank3 i) ≃ Fin 28 :=
  (bankEquiv (bank3OK i)).trans (receiptOrderEquiv (bank3ReceiptOrder i)
    (bank3ReceiptSize i) (bank3ReceiptNodup i) (bank3ReceiptBound i))

abbrev bank3S (i : Fin 13) := midFramesFor188 3 (next (bank3Donor i))

def bank3E (i : Fin 13) :
    Fin (71-bank3Succ i) ⊕ Fin (bank3Free i) ≃ Fin (bank3Owner i) :=
  finSumFinEquiv.trans (finCongr (bank3OK i).width)

theorem bank3Disj (i : Fin 13) :
    ∀ j k, outPart (bank3S i) j ≠ outPart (midFramesFor188 3 3) k :=
  midFramesFor188_disjoint 3 (next (bank3Donor i)) (by fin_cases i <;> decide +kernel)

theorem bank3_owner (i : Fin 13) :
    (frozenLabels (bank3OK i)).receiver=ownMiddle3 := by
  fin_cases i <;> rfl

theorem bank3_donor (i : Fin 13) :
    (frozenLabels (bank3OK i)).donor=lab roster (bank3Donor i) := by
  fin_cases i <;> rfl

theorem bank3_successor (i : Fin 13) :
    (frozenLabels (bank3OK i)).successor=lab roster (next (bank3Donor i)) := by
  fin_cases i <;> rfl

theorem bank3_core (i : Fin 13) :
    (bank3 i).cutoff=coreWidth (bank3Donor i) := by
  fin_cases i <;> rfl

abbrev middleD3 : Fin 43 ⊕ Fin 28 ≃ Fin 71 := midFramesFor188 3 3

def middleMatrix3 (i : Fin 45) :
    Matrix (Fin 28) (Fin 28) (MvPolynomial (RawVar 689 71) ℂ) :=
  Sum.elim (unitPoly midUnit3 middleD3)
    (fun j => bankMatrix (bank3OK j) (bank3S j) middleD3 (bank3E j)
      (bank3Order j)) (decodeMiddle3 i)

theorem middle3_local (i : Fin 45) :
    ∃ p : RawVar 689 71→ℂ, Function.Surjective
      (((middleMatrix3 i).map (eval p)).mulVec) := by
  cases h : decodeMiddle3 i with
  | inl j =>
    simpa only [middleMatrix3,h,Sum.elim_inl] using unitPoly_local midUnit3 middleD3 j
  | inr j =>
    obtain ⟨p,hp⟩ := bank_matrix_local (bank3OK j) (bank3S j) middleD3
      (bank3E j) (bank3Order j) (bank3Disj j)
    refine ⟨p,?_⟩
    rw [middleMatrix3,h,Sum.elim_inr, hp]
    exact fun v => ⟨v,Matrix.one_mulVec v⟩

def middleRows3 (x : RawVar 689 71 → ℂ) (s : Fin 45) (j : Fin 28) : Coords 71 :=
  Sum.elim (fun i => middleRaw x (midUnit3.labels i j))
    (fun i k => eval x (nestedRow (frozenLabels (bank3OK i))
      (bank3S i) (bank3E i)
      (unitsEmb (bank3OK i)) (survivorsEmb (bank3OK i)) (bank3 i).cutoff
      ((bank3Order i).symm j) k)) (decodeMiddle3 s)

theorem middleRows3_project (x : RawVar 689 71 → ℂ) (s : Fin 45) (j : Fin 28) :
    vecMul (middleRows3 x s j) (middleChart roster (midFramesFor188 3) x 3) =
      ((middleMatrix3 s).map (eval x)).col j := by
  rw [middleChart,middlePoly]
  cases hi : decodeMiddle3 s with
  | inl i =>
    simp only [middleRows3,middleMatrix3,hi,Sum.elim_inl]
    exact (unitPoly_col midUnit3 middleD3 i x j).symm
  | inr i =>
    simp only [middleRows3,middleMatrix3,hi,Sum.elim_inr]
    have hh := bank_column_readback (bank3OK i) (bank3S i) middleD3
      (bank3E i) (bank3Order i) x j
    dsimp only at hh
    rw [bank3_owner] at hh
    have hm : (markRows (b:=71) ownMiddle3).map (eval x) =
        labels (middleRaw x) ownMiddle3 := by
      funext i k
      change eval x (rawPoly (ownMiddle3 i) k) = x (ownMiddle3 i,k)
      simp only [rawPoly,eval_X]
    change vecMul _ ((polyHead (s:=43) (b:=71) middleD3 (markRows ownMiddle3)).map (eval x)) = _
    rw [eval_polyHead,hm]
    exact hh

#print axioms middle3_local
#print axioms middleRows3_project
end
end RectangularH3.SmallWide.Paired186.Ordinary
