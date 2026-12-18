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

def midUnitSlots9 (i : Fin 30) : Fin 45 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,22,23,24,25,26,27,28,29,30,31,32,33,34,35,37,42] : Array (Fin 45))[i.val]!
def bankSlots9 (i : Fin 15) : Fin 45 := (#[14,15,16,17,18,19,20,21,36,38,39,40,41,43,44] : Array (Fin 45))[i.val]!
def decodeMiddle9 (i : Fin 45) : Fin 30 ⊕ Fin 15 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inr 8,.inl 28,.inr 9,.inr 10,.inr 11,.inr 12,.inl 29,.inr 13,.inr 14] : Array (Fin 30 ⊕ Fin 15))[i.val]!

theorem middle9_slot_readback (i : Fin 45) :
    Sum.elim midUnitSlots9 bankSlots9 (decodeMiddle9 i)=i := by
  fin_cases i <;> decide +kernel

def unit9MiddleLabels (i : Fin 30) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,259]
  | 1 => [11,12,13,14,15,16,17,18,19,20,21,302,301,303,304,305,306,307,308,309,310,311,312,313,314,315,316,260]
  | 2 => [22,23,24,25,26,27,28,29,30,31,32,303,301,302,304,305,306,307,308,309,310,311,312,313,314,315,316,261]
  | 3 => [33,34,35,36,37,38,39,40,41,42,43,304,301,302,303,305,306,307,308,309,310,311,312,313,314,315,316,262]
  | 4 => [44,45,46,47,48,49,50,51,52,53,54,305,301,302,303,304,306,307,308,309,310,311,312,313,314,315,316,263]
  | 5 => [55,56,57,58,59,60,61,62,63,64,65,306,301,302,303,304,305,307,308,309,310,311,312,313,314,315,316,264]
  | 6 => [66,67,68,69,70,71,72,73,74,75,76,307,301,302,303,304,305,306,308,309,310,311,312,313,314,315,316,265]
  | 7 => [77,78,79,80,81,82,83,84,85,86,87,308,301,302,303,304,305,306,307,309,310,311,312,313,314,315,316,266]
  | 8 => [88,89,90,91,92,93,94,95,96,97,98,309,301,302,303,304,305,306,307,308,310,311,312,313,314,315,316,267]
  | 9 => [99,100,101,102,103,104,105,106,107,108,109,310,301,302,303,304,305,306,307,308,309,311,312,313,314,315,316,268]
  | 10 => [110,111,112,113,114,115,116,117,118,119,120,311,301,302,303,304,305,306,307,308,309,310,312,313,314,315,316,269]
  | 11 => [121,122,123,124,125,126,127,128,129,130,131,312,301,302,303,304,305,306,307,308,309,310,311,313,314,315,316,270]
  | 12 => [132,133,134,135,136,137,138,139,140,141,142,313,301,302,303,304,305,306,307,308,309,310,311,312,314,315,316,271]
  | 13 => [143,144,145,146,147,148,149,150,151,152,153,314,301,302,303,304,305,306,307,308,309,310,311,312,313,315,316,286]
  | 14 => [244,245,246,247,248,249,250,251,252,253,254,315,301,302,303,304,305,306,307,308,309,310,311,312,313,314,273,272]
  | 15 => [255,256,257,430,431,432,433,434,435,436,437,316,301,302,303,304,305,306,307,308,309,310,311,312,313,314,274,272]
  | 16 => [438,439,440,441,442,443,444,445,446,447,448,317,301,302,303,304,305,306,307,308,309,310,311,312,313,314,275,272]
  | 17 => [449,450,451,452,453,454,455,456,457,458,459,318,301,302,303,304,305,306,307,308,309,310,311,312,313,314,276,272]
  | 18 => [460,461,462,463,464,465,466,467,468,469,470,319,301,302,303,304,305,306,307,308,309,310,311,312,313,314,277,272]
  | 19 => [471,472,473,474,475,476,477,478,479,480,481,320,301,302,303,304,305,306,307,308,309,310,311,312,313,314,278,272]
  | 20 => [482,483,484,485,486,487,488,489,490,491,492,321,301,302,303,304,305,306,307,308,309,310,311,312,313,314,279,272]
  | 21 => [493,494,495,496,497,498,499,500,501,502,503,322,301,302,303,304,305,306,307,308,309,310,311,312,313,314,280,272]
  | 22 => [504,505,506,507,508,509,510,511,512,513,514,323,301,302,303,304,305,306,307,308,309,310,311,312,313,314,281,272]
  | 23 => [515,516,517,518,519,520,521,522,523,524,525,324,301,302,303,304,305,306,307,308,309,310,311,312,313,314,282,272]
  | 24 => [526,527,528,529,530,531,532,533,534,535,536,325,301,302,303,304,305,306,307,308,309,310,311,312,313,314,283,272]
  | 25 => [537,538,539,540,541,542,543,544,545,546,547,326,301,302,303,304,305,306,307,308,309,310,311,312,313,314,284,272]
  | 26 => [548,549,550,551,552,553,554,555,556,557,558,327,301,302,303,304,305,306,307,308,309,310,311,312,313,314,285,272]
  | 27 => [559,560,561,562,563,564,565,566,567,568,569,570,328,301,302,303,304,305,306,307,308,309,310,311,312,313,314,258]
  | 28 => [586,587,588,589,590,591,592,593,594,595,596,597,343,329,330,331,332,333,334,335,336,342,298,293,294,295,296,297]
  | 29 => [639,640,641,642,643,644,645,646,647,648,649,650,341,329,330,331,332,333,334,335,336,300,293,294,295,296,297,299]
  | _ => default

def bank9 (i : Fin 15) : BankSpec :=
  match i.val with
  | 0 => ⟨301,344,387,28,[28],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14],[154,155,156,157,158,159,160,161,162,163,164,287],[]⟩
  | 1 => ⟨301,344,387,28,[29,28],[1,2,3,4,5,6,7,8,9,10,11,12,13,14],[165,166,167,168,169,170,171,172,173,174,175,288],[]⟩
  | 2 => ⟨301,344,387,28,[30,28,29],[2,3,4,5,6,7,8,9,10,11,12,13,14],[176,177,178,179,180,181,182,183,184,185,186,289],[]⟩
  | 3 => ⟨301,344,387,28,[31,28,29,30],[3,4,5,6,7,8,9,10,11,12,13,14],[187,188,189,190,191,192,193,194,195,196,197,290],[]⟩
  | 4 => ⟨301,344,387,28,[32,28,29,30,31],[4,5,6,7,8,9,10,11,12,13,14],[198,199,200,201,202,203,204,205,206,207,208,291],[]⟩
  | 5 => ⟨301,344,387,28,[33,28,29,30,31,32],[5,6,7,8,9,10,11,12,13,14],[209,210,211,212,213,214,215,216,217,218,219,292],[]⟩
  | 6 => ⟨301,344,387,28,[34,28,29,30,31,32,33],[6,7,8,9,10,11,12,13,14],[220,221,222,223,224,225,226,227,228,229,230,231],[]⟩
  | 7 => ⟨301,344,387,28,[35,28,29,30,31,32,33,34],[7,8,9,10,11,12,13,14],[232,233,234,235,236,237,238,239,240,241,242,243],[]⟩
  | 8 => ⟨301,344,387,28,[41,28,29,30,31,32,33,34,35],[13,14],[571,572,573,574,575,576,577,578,579,580,581,582,583,584,585,272,273],[]⟩
  | 9 => ⟨258,301,387,28,[37,35,36],[9,10,11,12,13,14],[598,599,600,601,602,603,604,605,606,607],[36,28,29,30,31,32,33,34,35]⟩
  | 10 => ⟨258,301,387,28,[38,35,36,37],[10,11,12,13,14],[608,609,610,611,612,613,614,615,616,617],[37,28,29,30,31,32,33,34,35]⟩
  | 11 => ⟨258,301,387,28,[39,35,36,37,38],[11,12,13,14],[618,619,620,621,622,623,624,625,626,627],[38,28,29,30,31,32,33,34,35]⟩
  | 12 => ⟨258,301,387,28,[41,35,36,37,38,39],[13,14],[628,629,630,631,632,633,634,635,636,637,638],[39,28,29,30,31,32,33,34,35]⟩
  | 13 => ⟨258,301,387,28,[35],[7,8,9,10,11,12,13,14],[651,652,653,654,655,656,657,658,659,660,661,662,663,664,665,666,667,668,669],[]⟩
  | 14 => ⟨258,301,387,28,[36,35],[8,9,10,11,12,13,14],[670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def bank9ReceiptOrder (i : Fin 15) : List ℕ :=
  match i.val with
  | 0 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 1 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 2 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 3 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 4 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 5 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 6 => [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11]
  | 7 => [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11]
  | 8 => [15,16,17,18,19,20,21,22,23,24,25,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,26,27]
  | 9 => [19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 10 => [19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 11 => [19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 12 => [20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 13 => [19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 14 => [19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | _ => default


def ownMiddle9 : Fin 43 ↪ Fin 689 := lab roster 9

theorem ownMiddle9_val (i : Fin 43) : (ownMiddle9 i).val=387+i.val := rfl

set_option maxHeartbeats 1500000 in
theorem unit9OK (i : Fin 30) : UnitListOK 689 387 43 28 (unit9MiddleLabels i) := by
  fin_cases i <;> constructor <;> decide +kernel

def midUnit9 : UnitBlock (I:=Fin 30) (b:=71) ownMiddle9 :=
  listedUnitBlock ownMiddle9 ownMiddle9_val unit9MiddleLabels unit9OK

def bank9Donor (i : Fin 15) : Fin 16 :=
  (#[7,7,7,7,7,7,7,7,7,6,6,6,6,6,6] : Array (Fin 16))[i.val]!

abbrev bank9Owner (i : Fin 15) := mass (bank9Donor i)
abbrev bank9Succ (i : Fin 15) := mass (next (bank9Donor i))
abbrev bank9Free (i : Fin 15) := bank9Owner i - (71-bank9Succ i)

set_option maxHeartbeats 2000000 in
theorem bank9OK (i : Fin 15) : BankOK 689 71 (bank9Owner i) (bank9Succ i) 43
    (bank9Free i) (bank9 i) := by
  fin_cases i <;> constructor <;> decide +kernel

theorem bank9ReceiptSize (i : Fin 15) : (bank9ReceiptOrder i).length=28 := by
  fin_cases i <;> decide +kernel

theorem bank9ReceiptNodup (i : Fin 15) : (bank9ReceiptOrder i).Nodup := by
  fin_cases i <;> decide +kernel

theorem bank9ReceiptBound (i : Fin 15) :
    (bank9ReceiptOrder i).all (fun j => j<28)=true := by
  fin_cases i <;> decide +kernel

def bank9Order (i : Fin 15) : BankIndex (bank9 i) ≃ Fin 28 :=
  (bankEquiv (bank9OK i)).trans (receiptOrderEquiv (bank9ReceiptOrder i)
    (bank9ReceiptSize i) (bank9ReceiptNodup i) (bank9ReceiptBound i))

abbrev bank9S (i : Fin 15) := midFramesFor188 9 (next (bank9Donor i))

def bank9E (i : Fin 15) :
    Fin (71-bank9Succ i) ⊕ Fin (bank9Free i) ≃ Fin (bank9Owner i) :=
  finSumFinEquiv.trans (finCongr (bank9OK i).width)

theorem bank9Disj (i : Fin 15) :
    ∀ j k, outPart (bank9S i) j ≠ outPart (midFramesFor188 9 9) k :=
  midFramesFor188_disjoint 9 (next (bank9Donor i)) (by fin_cases i <;> decide +kernel)

theorem bank9_owner (i : Fin 15) :
    (frozenLabels (bank9OK i)).receiver=ownMiddle9 := by
  fin_cases i <;> rfl

theorem bank9_donor (i : Fin 15) :
    (frozenLabels (bank9OK i)).donor=lab roster (bank9Donor i) := by
  fin_cases i <;> rfl

theorem bank9_successor (i : Fin 15) :
    (frozenLabels (bank9OK i)).successor=lab roster (next (bank9Donor i)) := by
  fin_cases i <;> rfl

theorem bank9_core (i : Fin 15) :
    (bank9 i).cutoff=coreWidth (bank9Donor i) := by
  fin_cases i <;> rfl

abbrev middleD9 : Fin 43 ⊕ Fin 28 ≃ Fin 71 := midFramesFor188 9 9

def middleMatrix9 (i : Fin 45) :
    Matrix (Fin 28) (Fin 28) (MvPolynomial (RawVar 689 71) ℂ) :=
  Sum.elim (unitPoly midUnit9 middleD9)
    (fun j => bankMatrix (bank9OK j) (bank9S j) middleD9 (bank9E j)
      (bank9Order j)) (decodeMiddle9 i)

theorem middle9_local (i : Fin 45) :
    ∃ p : RawVar 689 71→ℂ, Function.Surjective
      (((middleMatrix9 i).map (eval p)).mulVec) := by
  cases h : decodeMiddle9 i with
  | inl j =>
    simpa only [middleMatrix9,h,Sum.elim_inl] using unitPoly_local midUnit9 middleD9 j
  | inr j =>
    obtain ⟨p,hp⟩ := bank_matrix_local (bank9OK j) (bank9S j) middleD9
      (bank9E j) (bank9Order j) (bank9Disj j)
    refine ⟨p,?_⟩
    rw [middleMatrix9,h,Sum.elim_inr, hp]
    exact fun v => ⟨v,Matrix.one_mulVec v⟩

def middleRows9 (x : RawVar 689 71 → ℂ) (s : Fin 45) (j : Fin 28) : Coords 71 :=
  Sum.elim (fun i => middleRaw x (midUnit9.labels i j))
    (fun i k => eval x (nestedRow (frozenLabels (bank9OK i))
      (bank9S i) (bank9E i)
      (unitsEmb (bank9OK i)) (survivorsEmb (bank9OK i)) (bank9 i).cutoff
      ((bank9Order i).symm j) k)) (decodeMiddle9 s)

theorem middleRows9_project (x : RawVar 689 71 → ℂ) (s : Fin 45) (j : Fin 28) :
    vecMul (middleRows9 x s j) (middleChart roster (midFramesFor188 9) x 9) =
      ((middleMatrix9 s).map (eval x)).col j := by
  rw [middleChart,middlePoly]
  cases hi : decodeMiddle9 s with
  | inl i =>
    simp only [middleRows9,middleMatrix9,hi,Sum.elim_inl]
    exact (unitPoly_col midUnit9 middleD9 i x j).symm
  | inr i =>
    simp only [middleRows9,middleMatrix9,hi,Sum.elim_inr]
    have hh := bank_column_readback (bank9OK i) (bank9S i) middleD9
      (bank9E i) (bank9Order i) x j
    dsimp only at hh
    rw [bank9_owner] at hh
    have hm : (markRows (b:=71) ownMiddle9).map (eval x) =
        labels (middleRaw x) ownMiddle9 := by
      funext i k
      change eval x (rawPoly (ownMiddle9 i) k) = x (ownMiddle9 i,k)
      simp only [rawPoly,eval_X]
    change vecMul _ ((polyHead (s:=43) (b:=71) middleD9 (markRows ownMiddle9)).map (eval x)) = _
    rw [eval_polyHead,hm]
    exact hh

#print axioms middle9_local
#print axioms middleRows9_project
end
end RectangularH3.SmallWide.Paired186.Ordinary
