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

def midUnitSlots5 (i : Fin 30) : Fin 45 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,35,42] : Array (Fin 45))[i.val]!
def bankSlots5 (i : Fin 15) : Fin 45 := (#[13,14,15,16,17,18,34,36,37,38,39,40,41,43,44] : Array (Fin 45))[i.val]!
def decodeMiddle5 (i : Fin 45) : Fin 30 ⊕ Fin 15 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inr 6,.inl 28,.inr 7,.inr 8,.inr 9,.inr 10,.inr 11,.inr 12,.inl 29,.inr 13,.inr 14] : Array (Fin 30 ⊕ Fin 15))[i.val]!

theorem middle5_slot_readback (i : Fin 45) :
    Sum.elim midUnitSlots5 bankSlots5 (decodeMiddle5 i)=i := by
  fin_cases i <;> decide +kernel

def unit5MiddleLabels (i : Fin 30) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,87]
  | 1 => [11,12,13,14,15,16,17,18,19,20,21,130,129,131,132,133,134,135,136,137,138,139,140,141,142,143,144,88]
  | 2 => [22,23,24,25,26,27,28,29,30,31,32,131,129,130,132,133,134,135,136,137,138,139,140,141,142,143,144,89]
  | 3 => [33,34,35,36,37,38,39,40,41,42,43,132,129,130,131,133,134,135,136,137,138,139,140,141,142,143,144,90]
  | 4 => [44,45,46,47,48,49,50,51,52,53,54,133,129,130,131,132,134,135,136,137,138,139,140,141,142,143,144,91]
  | 5 => [55,56,57,58,59,60,61,62,63,64,65,134,129,130,131,132,133,135,136,137,138,139,140,141,142,143,144,92]
  | 6 => [66,67,68,69,70,71,72,73,74,75,76,135,129,130,131,132,133,134,136,137,138,139,140,141,142,143,144,93]
  | 7 => [77,78,79,80,81,82,83,84,85,258,259,136,129,130,131,132,133,134,135,137,138,139,140,141,142,143,144,94]
  | 8 => [260,261,262,263,264,265,266,267,268,269,270,137,129,130,131,132,133,134,135,136,138,139,140,141,142,143,144,95]
  | 9 => [271,272,273,274,275,276,277,278,279,280,281,138,129,130,131,132,133,134,135,136,137,139,140,141,142,143,144,96]
  | 10 => [282,283,284,285,286,287,288,289,290,291,292,139,129,130,131,132,133,134,135,136,137,138,140,141,142,143,144,97]
  | 11 => [293,294,295,296,297,298,299,300,301,302,303,140,129,130,131,132,133,134,135,136,137,138,139,141,142,143,144,114]
  | 12 => [304,305,306,307,308,309,310,311,312,313,314,141,129,130,131,132,133,134,135,136,137,138,139,140,142,143,144,115]
  | 13 => [383,384,385,386,387,388,389,390,391,392,142,129,130,131,132,133,134,135,136,137,138,139,140,141,100,98,99,101]
  | 14 => [393,394,395,396,397,398,399,400,401,402,143,129,130,131,132,133,134,135,136,137,138,139,140,141,101,98,99,100]
  | 15 => [403,404,405,406,407,408,409,410,411,412,144,129,130,131,132,133,134,135,136,137,138,139,140,141,102,98,99,100]
  | 16 => [413,414,415,416,417,418,419,420,421,422,145,129,130,131,132,133,134,135,136,137,138,139,140,141,103,98,99,100]
  | 17 => [423,424,425,426,427,428,429,430,431,432,146,129,130,131,132,133,134,135,136,137,138,139,140,141,104,98,99,100]
  | 18 => [433,434,435,436,437,438,439,440,441,442,147,129,130,131,132,133,134,135,136,137,138,139,140,141,105,98,99,100]
  | 19 => [443,444,445,446,447,448,449,450,451,452,148,129,130,131,132,133,134,135,136,137,138,139,140,141,106,98,99,100]
  | 20 => [453,454,455,456,457,458,459,460,461,462,149,129,130,131,132,133,134,135,136,137,138,139,140,141,107,98,99,100]
  | 21 => [463,464,465,466,467,468,469,470,471,472,150,129,130,131,132,133,134,135,136,137,138,139,140,141,108,98,99,100]
  | 22 => [473,474,475,476,477,478,479,480,481,482,151,129,130,131,132,133,134,135,136,137,138,139,140,141,109,98,99,100]
  | 23 => [483,484,485,486,487,488,489,490,491,492,152,129,130,131,132,133,134,135,136,137,138,139,140,141,110,98,99,100]
  | 24 => [493,494,495,496,497,498,499,500,501,502,153,129,130,131,132,133,134,135,136,137,138,139,140,141,111,98,99,100]
  | 25 => [503,504,505,506,507,508,509,510,511,512,154,129,130,131,132,133,134,135,136,137,138,139,140,141,112,98,99,100]
  | 26 => [513,514,515,516,517,518,519,520,521,522,155,129,130,131,132,133,134,135,136,137,138,139,140,141,113,98,99,100]
  | 27 => [523,524,525,526,527,528,529,530,531,532,533,534,535,156,129,130,131,132,133,134,135,136,137,138,139,140,141,86]
  | 28 => [551,552,553,554,555,556,557,558,559,560,561,562,563,564,565,566,171,157,158,159,160,161,162,170,98,99,100,101]
  | 29 => [637,638,639,640,641,642,643,644,645,646,647,648,649,650,651,652,169,157,158,159,160,161,162,124,120,121,122,123]
  | _ => default

def bank5 (i : Fin 15) : BankSpec :=
  match i.val with
  | 0 => ⟨129,172,215,28,[28],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14],[315,316,317,318,319,320,321,322,323,324,325,116],[]⟩
  | 1 => ⟨129,172,215,28,[29,28],[1,2,3,4,5,6,7,8,9,10,11,12,13,14],[326,327,328,329,330,331,332,333,334,335,336,117],[]⟩
  | 2 => ⟨129,172,215,28,[30,28,29],[2,3,4,5,6,7,8,9,10,11,12,13,14],[337,338,339,340,341,342,343,344,345,346,347,118],[]⟩
  | 3 => ⟨129,172,215,28,[31,28,29,30],[3,4,5,6,7,8,9,10,11,12,13,14],[348,349,350,351,352,353,354,355,356,357,358,119],[]⟩
  | 4 => ⟨129,172,215,28,[32,28,29,30,31],[4,5,6,7,8,9,10,11,12,13,14],[359,360,361,362,363,364,365,366,367,368,369,370],[]⟩
  | 5 => ⟨129,172,215,28,[33,28,29,30,31,32],[5,6,7,8,9,10,11,12,13,14],[371,372,373,374,375,376,377,378,379,380,381,382],[]⟩
  | 6 => ⟨129,172,215,28,[41,28,29,30,31,32,33],[13,14],[536,537,538,539,540,541,542,543,544,545,546,547,548,549,550,99,98,100,101],[]⟩
  | 7 => ⟨86,129,215,28,[36,34,35],[8,9,10,11,12,13,14],[567,568,569,570,571,572,573,574,575,576,577],[34,28,29,30,31,32,33]⟩
  | 8 => ⟨86,129,215,28,[37,34,35,36],[9,10,11,12,13,14],[578,579,580,581,582,583,584,585,586,587,588],[35,28,29,30,31,32,33]⟩
  | 9 => ⟨86,129,215,28,[39,34,35,36,37],[11,12,13,14],[589,590,591,592,593,594,595,596,597,598,599,600],[36,28,29,30,31,32,33]⟩
  | 10 => ⟨86,129,215,28,[40,34,35,36,37,39],[12,13,14],[601,602,603,604,605,606,607,608,609,610,611,612],[37,28,29,30,31,32,33]⟩
  | 11 => ⟨86,129,215,28,[41,34,35,36,37,39,40],[13,14],[613,614,615,616,617,618,619,620,621,622,623,624],[38,28,29,30,31,32,33]⟩
  | 12 => ⟨86,129,215,28,[42,34,35,36,37,39,40,41],[14],[625,626,627,628,629,630,631,632,633,634,635,636],[39,28,29,30,31,32,33]⟩
  | 13 => ⟨86,129,215,28,[34],[6,7,8,9,10,11,12,13,14],[653,654,655,656,657,658,659,660,661,662,663,664,665,666,667,668,669,670],[]⟩
  | 14 => ⟨86,129,215,28,[35,34],[7,8,9,10,11,12,13,14],[671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def bank5ReceiptOrder (i : Fin 15) : List ℕ :=
  match i.val with
  | 0 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 1 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 2 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 3 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 4 => [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11]
  | 5 => [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11]
  | 6 => [15,16,17,18,19,20,21,22,23,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,24,25,26,27]
  | 7 => [18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
  | 8 => [18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
  | 9 => [19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 10 => [19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 11 => [19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 12 => [19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 13 => [18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
  | 14 => [18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
  | _ => default


def ownMiddle5 : Fin 43 ↪ Fin 689 := lab roster 5

theorem ownMiddle5_val (i : Fin 43) : (ownMiddle5 i).val=215+i.val := rfl

set_option maxHeartbeats 1500000 in
theorem unit5OK (i : Fin 30) : UnitListOK 689 215 43 28 (unit5MiddleLabels i) := by
  fin_cases i <;> constructor <;> decide +kernel

def midUnit5 : UnitBlock (I:=Fin 30) (b:=71) ownMiddle5 :=
  listedUnitBlock ownMiddle5 ownMiddle5_val unit5MiddleLabels unit5OK

def bank5Donor (i : Fin 15) : Fin 16 :=
  (#[3,3,3,3,3,3,3,2,2,2,2,2,2,2,2] : Array (Fin 16))[i.val]!

abbrev bank5Owner (i : Fin 15) := mass (bank5Donor i)
abbrev bank5Succ (i : Fin 15) := mass (next (bank5Donor i))
abbrev bank5Free (i : Fin 15) := bank5Owner i - (71-bank5Succ i)

set_option maxHeartbeats 2000000 in
theorem bank5OK (i : Fin 15) : BankOK 689 71 (bank5Owner i) (bank5Succ i) 43
    (bank5Free i) (bank5 i) := by
  fin_cases i <;> constructor <;> decide +kernel

theorem bank5ReceiptSize (i : Fin 15) : (bank5ReceiptOrder i).length=28 := by
  fin_cases i <;> decide +kernel

theorem bank5ReceiptNodup (i : Fin 15) : (bank5ReceiptOrder i).Nodup := by
  fin_cases i <;> decide +kernel

theorem bank5ReceiptBound (i : Fin 15) :
    (bank5ReceiptOrder i).all (fun j => j<28)=true := by
  fin_cases i <;> decide +kernel

def bank5Order (i : Fin 15) : BankIndex (bank5 i) ≃ Fin 28 :=
  (bankEquiv (bank5OK i)).trans (receiptOrderEquiv (bank5ReceiptOrder i)
    (bank5ReceiptSize i) (bank5ReceiptNodup i) (bank5ReceiptBound i))

abbrev bank5S (i : Fin 15) := midFramesFor188 5 (next (bank5Donor i))

def bank5E (i : Fin 15) :
    Fin (71-bank5Succ i) ⊕ Fin (bank5Free i) ≃ Fin (bank5Owner i) :=
  finSumFinEquiv.trans (finCongr (bank5OK i).width)

theorem bank5Disj (i : Fin 15) :
    ∀ j k, outPart (bank5S i) j ≠ outPart (midFramesFor188 5 5) k :=
  midFramesFor188_disjoint 5 (next (bank5Donor i)) (by fin_cases i <;> decide +kernel)

theorem bank5_owner (i : Fin 15) :
    (frozenLabels (bank5OK i)).receiver=ownMiddle5 := by
  fin_cases i <;> rfl

theorem bank5_donor (i : Fin 15) :
    (frozenLabels (bank5OK i)).donor=lab roster (bank5Donor i) := by
  fin_cases i <;> rfl

theorem bank5_successor (i : Fin 15) :
    (frozenLabels (bank5OK i)).successor=lab roster (next (bank5Donor i)) := by
  fin_cases i <;> rfl

theorem bank5_core (i : Fin 15) :
    (bank5 i).cutoff=coreWidth (bank5Donor i) := by
  fin_cases i <;> rfl

abbrev middleD5 : Fin 43 ⊕ Fin 28 ≃ Fin 71 := midFramesFor188 5 5

def middleMatrix5 (i : Fin 45) :
    Matrix (Fin 28) (Fin 28) (MvPolynomial (RawVar 689 71) ℂ) :=
  Sum.elim (unitPoly midUnit5 middleD5)
    (fun j => bankMatrix (bank5OK j) (bank5S j) middleD5 (bank5E j)
      (bank5Order j)) (decodeMiddle5 i)

theorem middle5_local (i : Fin 45) :
    ∃ p : RawVar 689 71→ℂ, Function.Surjective
      (((middleMatrix5 i).map (eval p)).mulVec) := by
  cases h : decodeMiddle5 i with
  | inl j =>
    simpa only [middleMatrix5,h,Sum.elim_inl] using unitPoly_local midUnit5 middleD5 j
  | inr j =>
    obtain ⟨p,hp⟩ := bank_matrix_local (bank5OK j) (bank5S j) middleD5
      (bank5E j) (bank5Order j) (bank5Disj j)
    refine ⟨p,?_⟩
    rw [middleMatrix5,h,Sum.elim_inr, hp]
    exact fun v => ⟨v,Matrix.one_mulVec v⟩

def middleRows5 (x : RawVar 689 71 → ℂ) (s : Fin 45) (j : Fin 28) : Coords 71 :=
  Sum.elim (fun i => middleRaw x (midUnit5.labels i j))
    (fun i k => eval x (nestedRow (frozenLabels (bank5OK i))
      (bank5S i) (bank5E i)
      (unitsEmb (bank5OK i)) (survivorsEmb (bank5OK i)) (bank5 i).cutoff
      ((bank5Order i).symm j) k)) (decodeMiddle5 s)

theorem middleRows5_project (x : RawVar 689 71 → ℂ) (s : Fin 45) (j : Fin 28) :
    vecMul (middleRows5 x s j) (middleChart roster (midFramesFor188 5) x 5) =
      ((middleMatrix5 s).map (eval x)).col j := by
  rw [middleChart,middlePoly]
  cases hi : decodeMiddle5 s with
  | inl i =>
    simp only [middleRows5,middleMatrix5,hi,Sum.elim_inl]
    exact (unitPoly_col midUnit5 middleD5 i x j).symm
  | inr i =>
    simp only [middleRows5,middleMatrix5,hi,Sum.elim_inr]
    have hh := bank_column_readback (bank5OK i) (bank5S i) middleD5
      (bank5E i) (bank5Order i) x j
    dsimp only at hh
    rw [bank5_owner] at hh
    have hm : (markRows (b:=71) ownMiddle5).map (eval x) =
        labels (middleRaw x) ownMiddle5 := by
      funext i k
      change eval x (rawPoly (ownMiddle5 i) k) = x (ownMiddle5 i,k)
      simp only [rawPoly,eval_X]
    change vecMul _ ((polyHead (s:=43) (b:=71) middleD5 (markRows ownMiddle5)).map (eval x)) = _
    rw [eval_polyHead,hm]
    exact hh

#print axioms middle5_local
#print axioms middleRows5_project
end
end RectangularH3.SmallWide.Paired186.Ordinary
