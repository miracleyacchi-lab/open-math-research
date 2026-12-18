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

def midUnitSlots7 (i : Fin 28) : Fin 45 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34] : Array (Fin 45))[i.val]!
def bankSlots7 (i : Fin 17) : Fin 45 := (#[13,14,15,16,17,18,19,35,36,37,38,39,40,41,42,43,44] : Array (Fin 45))[i.val]!
def decodeMiddle7 (i : Fin 45) : Fin 28 ⊕ Fin 17 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inr 7,.inr 8,.inr 9,.inr 10,.inr 11,.inr 12,.inr 13,.inr 14,.inr 15,.inr 16] : Array (Fin 28 ⊕ Fin 17))[i.val]!

theorem middle7_slot_readback (i : Fin 45) :
    Sum.elim midUnitSlots7 bankSlots7 (decodeMiddle7 i)=i := by
  fin_cases i <;> decide +kernel

def unit7MiddleLabels (i : Fin 28) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,173]
  | 1 => [11,12,13,14,15,16,17,18,19,20,21,216,215,217,218,219,220,221,222,223,224,225,226,227,228,229,230,174]
  | 2 => [22,23,24,25,26,27,28,29,30,31,32,217,215,216,218,219,220,221,222,223,224,225,226,227,228,229,230,175]
  | 3 => [33,34,35,36,37,38,39,40,41,42,43,218,215,216,217,219,220,221,222,223,224,225,226,227,228,229,230,176]
  | 4 => [44,45,46,47,48,49,50,51,52,53,54,219,215,216,217,218,220,221,222,223,224,225,226,227,228,229,230,177]
  | 5 => [55,56,57,58,59,60,61,62,63,64,65,220,215,216,217,218,219,221,222,223,224,225,226,227,228,229,230,178]
  | 6 => [66,67,68,69,70,71,72,73,74,75,76,221,215,216,217,218,219,220,222,223,224,225,226,227,228,229,230,179]
  | 7 => [77,78,79,80,81,82,83,84,85,86,87,222,215,216,217,218,219,220,221,223,224,225,226,227,228,229,230,180]
  | 8 => [88,89,90,91,92,93,94,95,96,97,98,223,215,216,217,218,219,220,221,222,224,225,226,227,228,229,230,181]
  | 9 => [99,100,101,102,103,104,105,106,107,108,109,224,215,216,217,218,219,220,221,222,223,225,226,227,228,229,230,182]
  | 10 => [110,111,112,113,114,115,116,117,118,119,120,225,215,216,217,218,219,220,221,222,223,224,226,227,228,229,230,183]
  | 11 => [121,122,123,124,125,126,127,128,129,130,131,226,215,216,217,218,219,220,221,222,223,224,225,227,228,229,230,184]
  | 12 => [132,133,134,135,136,137,138,139,140,141,142,227,215,216,217,218,219,220,221,222,223,224,225,226,228,229,230,200]
  | 13 => [394,395,396,397,398,399,400,401,402,403,404,228,215,216,217,218,219,220,221,222,223,224,225,226,227,187,185,186]
  | 14 => [405,406,407,408,409,410,411,412,413,414,415,229,215,216,217,218,219,220,221,222,223,224,225,226,227,188,185,186]
  | 15 => [416,417,418,419,420,421,422,423,424,425,426,230,215,216,217,218,219,220,221,222,223,224,225,226,227,189,185,186]
  | 16 => [427,428,429,430,431,432,433,434,435,436,437,231,215,216,217,218,219,220,221,222,223,224,225,226,227,190,185,186]
  | 17 => [438,439,440,441,442,443,444,445,446,447,448,232,215,216,217,218,219,220,221,222,223,224,225,226,227,191,185,186]
  | 18 => [449,450,451,452,453,454,455,456,457,458,459,233,215,216,217,218,219,220,221,222,223,224,225,226,227,192,185,186]
  | 19 => [460,461,462,463,464,465,466,467,468,469,470,234,215,216,217,218,219,220,221,222,223,224,225,226,227,193,185,186]
  | 20 => [471,472,473,474,475,476,477,478,479,480,481,235,215,216,217,218,219,220,221,222,223,224,225,226,227,194,185,186]
  | 21 => [482,483,484,485,486,487,488,489,490,491,492,236,215,216,217,218,219,220,221,222,223,224,225,226,227,195,185,186]
  | 22 => [493,494,495,496,497,498,499,500,501,502,503,237,215,216,217,218,219,220,221,222,223,224,225,226,227,196,185,186]
  | 23 => [504,505,506,507,508,509,510,511,512,513,514,238,215,216,217,218,219,220,221,222,223,224,225,226,227,197,185,186]
  | 24 => [515,516,517,518,519,520,521,522,523,524,525,239,215,216,217,218,219,220,221,222,223,224,225,226,227,198,185,186]
  | 25 => [526,527,528,529,530,531,532,533,534,535,536,240,215,216,217,218,219,220,221,222,223,224,225,226,227,199,185,186]
  | 26 => [537,538,539,540,541,542,543,544,545,546,547,548,241,215,216,217,218,219,220,221,222,223,224,225,226,227,207,206]
  | 27 => [549,550,551,552,553,554,555,556,557,558,559,560,561,242,215,216,217,218,219,220,221,222,223,224,225,226,227,172]
  | _ => default

def bank7 (i : Fin 17) : BankSpec :=
  match i.val with
  | 0 => ⟨215,258,301,28,[28],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14],[143,144,145,146,147,148,149,150,151,152,153,201],[]⟩
  | 1 => ⟨215,258,301,28,[29,28],[1,2,3,4,5,6,7,8,9,10,11,12,13,14],[154,155,156,157,158,159,160,161,162,163,164,202],[]⟩
  | 2 => ⟨215,258,301,28,[30,28,29],[2,3,4,5,6,7,8,9,10,11,12,13,14],[165,166,167,168,169,170,171,344,345,346,347,203],[]⟩
  | 3 => ⟨215,258,301,28,[31,28,29,30],[3,4,5,6,7,8,9,10,11,12,13,14],[348,349,350,351,352,353,354,355,356,357,358,204],[]⟩
  | 4 => ⟨215,258,301,28,[32,28,29,30,31],[4,5,6,7,8,9,10,11,12,13,14],[359,360,361,362,363,364,365,366,367,368,369,205],[]⟩
  | 5 => ⟨215,258,301,28,[33,28,29,30,31,32],[5,6,7,8,9,10,11,12,13,14],[370,371,372,373,374,375,376,377,378,379,380,381],[]⟩
  | 6 => ⟨215,258,301,28,[34,28,29,30,31,32,33],[6,7,8,9,10,11,12,13,14],[382,383,384,385,386,387,388,389,390,391,392,393],[]⟩
  | 7 => ⟨215,258,301,28,[38,28,29,30,31,32,33,34],[10,11,12,13,14],[562,563,564,565,566,567,568,569,570,571,572,573,186,185,187],[]⟩
  | 8 => ⟨215,258,301,28,[42,28,29,30,31,32,33,34,38],[14],[574,575,576,577,578,579,580,581,582,583,584,585,586,587,588,185,186,187],[]⟩
  | 9 => ⟨172,215,301,28,[40,34,36,37,38,39],[12,13,14],[589,590,591,592,593,594,595,596,597,598],[39,28,29,30,31,32,33,34,38]⟩
  | 10 => ⟨172,215,301,28,[41,34,36,37,38,39,40],[13,14],[599,600,601,602,603,604,605,606,607,608],[40,28,29,30,31,32,33,34,38]⟩
  | 11 => ⟨172,215,301,28,[42,34,36,37,38,39,40,41],[14],[609,610,611,612,613,614,615,616,617,618],[41,28,29,30,31,32,33,34,38]⟩
  | 12 => ⟨172,215,301,28,[37,34,36],[9,10,11,12,13,14],[619,620,621,622,623,624,625,626,627,628,629],[35,28,29,30,31,32,33,34]⟩
  | 13 => ⟨172,215,301,28,[38,34,36,37],[10,11,12,13,14],[630,631,632,633,634,635,636,637,638,639,640],[36,28,29,30,31,32,33,34]⟩
  | 14 => ⟨172,215,301,28,[39,34,36,37,38],[11,12,13,14],[641,642,643,644,645,646,647,648,649,650,651],[37,28,29,30,31,32,33,34]⟩
  | 15 => ⟨172,215,301,28,[34],[6,7,8,9,10,11,12,13,14],[652,653,654,655,656,657,658,659,660,661,662,663,664,665,666,667,668,669],[]⟩
  | 16 => ⟨172,215,301,28,[36,34],[8,9,10,11,12,13,14],[670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def bank7ReceiptOrder (i : Fin 17) : List ℕ :=
  match i.val with
  | 0 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 1 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 2 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 3 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 4 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 5 => [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11]
  | 6 => [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11]
  | 7 => [12,13,14,15,16,17,18,19,20,21,22,23,24,0,1,2,3,4,5,6,7,8,9,10,11,25,26,27]
  | 8 => [15,16,17,18,19,20,21,22,23,24,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,25,26,27]
  | 9 => [19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 10 => [19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 11 => [19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 12 => [19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 13 => [19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 14 => [19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 15 => [18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
  | 16 => [19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | _ => default


def ownMiddle7 : Fin 43 ↪ Fin 689 := lab roster 7

theorem ownMiddle7_val (i : Fin 43) : (ownMiddle7 i).val=301+i.val := rfl

set_option maxHeartbeats 1500000 in
theorem unit7OK (i : Fin 28) : UnitListOK 689 301 43 28 (unit7MiddleLabels i) := by
  fin_cases i <;> constructor <;> decide +kernel

def midUnit7 : UnitBlock (I:=Fin 28) (b:=71) ownMiddle7 :=
  listedUnitBlock ownMiddle7 ownMiddle7_val unit7MiddleLabels unit7OK

def bank7Donor (i : Fin 17) : Fin 16 :=
  (#[5,5,5,5,5,5,5,5,5,4,4,4,4,4,4,4,4] : Array (Fin 16))[i.val]!

abbrev bank7Owner (i : Fin 17) := mass (bank7Donor i)
abbrev bank7Succ (i : Fin 17) := mass (next (bank7Donor i))
abbrev bank7Free (i : Fin 17) := bank7Owner i - (71-bank7Succ i)

set_option maxHeartbeats 2000000 in
theorem bank7OK (i : Fin 17) : BankOK 689 71 (bank7Owner i) (bank7Succ i) 43
    (bank7Free i) (bank7 i) := by
  fin_cases i <;> constructor <;> decide +kernel

theorem bank7ReceiptSize (i : Fin 17) : (bank7ReceiptOrder i).length=28 := by
  fin_cases i <;> decide +kernel

theorem bank7ReceiptNodup (i : Fin 17) : (bank7ReceiptOrder i).Nodup := by
  fin_cases i <;> decide +kernel

theorem bank7ReceiptBound (i : Fin 17) :
    (bank7ReceiptOrder i).all (fun j => j<28)=true := by
  fin_cases i <;> decide +kernel

def bank7Order (i : Fin 17) : BankIndex (bank7 i) ≃ Fin 28 :=
  (bankEquiv (bank7OK i)).trans (receiptOrderEquiv (bank7ReceiptOrder i)
    (bank7ReceiptSize i) (bank7ReceiptNodup i) (bank7ReceiptBound i))

abbrev bank7S (i : Fin 17) := midFramesFor188 7 (next (bank7Donor i))

def bank7E (i : Fin 17) :
    Fin (71-bank7Succ i) ⊕ Fin (bank7Free i) ≃ Fin (bank7Owner i) :=
  finSumFinEquiv.trans (finCongr (bank7OK i).width)

theorem bank7Disj (i : Fin 17) :
    ∀ j k, outPart (bank7S i) j ≠ outPart (midFramesFor188 7 7) k :=
  midFramesFor188_disjoint 7 (next (bank7Donor i)) (by fin_cases i <;> decide +kernel)

theorem bank7_owner (i : Fin 17) :
    (frozenLabels (bank7OK i)).receiver=ownMiddle7 := by
  fin_cases i <;> rfl

theorem bank7_donor (i : Fin 17) :
    (frozenLabels (bank7OK i)).donor=lab roster (bank7Donor i) := by
  fin_cases i <;> rfl

theorem bank7_successor (i : Fin 17) :
    (frozenLabels (bank7OK i)).successor=lab roster (next (bank7Donor i)) := by
  fin_cases i <;> rfl

theorem bank7_core (i : Fin 17) :
    (bank7 i).cutoff=coreWidth (bank7Donor i) := by
  fin_cases i <;> rfl

abbrev middleD7 : Fin 43 ⊕ Fin 28 ≃ Fin 71 := midFramesFor188 7 7

def middleMatrix7 (i : Fin 45) :
    Matrix (Fin 28) (Fin 28) (MvPolynomial (RawVar 689 71) ℂ) :=
  Sum.elim (unitPoly midUnit7 middleD7)
    (fun j => bankMatrix (bank7OK j) (bank7S j) middleD7 (bank7E j)
      (bank7Order j)) (decodeMiddle7 i)

theorem middle7_local (i : Fin 45) :
    ∃ p : RawVar 689 71→ℂ, Function.Surjective
      (((middleMatrix7 i).map (eval p)).mulVec) := by
  cases h : decodeMiddle7 i with
  | inl j =>
    simpa only [middleMatrix7,h,Sum.elim_inl] using unitPoly_local midUnit7 middleD7 j
  | inr j =>
    obtain ⟨p,hp⟩ := bank_matrix_local (bank7OK j) (bank7S j) middleD7
      (bank7E j) (bank7Order j) (bank7Disj j)
    refine ⟨p,?_⟩
    rw [middleMatrix7,h,Sum.elim_inr, hp]
    exact fun v => ⟨v,Matrix.one_mulVec v⟩

def middleRows7 (x : RawVar 689 71 → ℂ) (s : Fin 45) (j : Fin 28) : Coords 71 :=
  Sum.elim (fun i => middleRaw x (midUnit7.labels i j))
    (fun i k => eval x (nestedRow (frozenLabels (bank7OK i))
      (bank7S i) (bank7E i)
      (unitsEmb (bank7OK i)) (survivorsEmb (bank7OK i)) (bank7 i).cutoff
      ((bank7Order i).symm j) k)) (decodeMiddle7 s)

theorem middleRows7_project (x : RawVar 689 71 → ℂ) (s : Fin 45) (j : Fin 28) :
    vecMul (middleRows7 x s j) (middleChart roster (midFramesFor188 7) x 7) =
      ((middleMatrix7 s).map (eval x)).col j := by
  rw [middleChart,middlePoly]
  cases hi : decodeMiddle7 s with
  | inl i =>
    simp only [middleRows7,middleMatrix7,hi,Sum.elim_inl]
    exact (unitPoly_col midUnit7 middleD7 i x j).symm
  | inr i =>
    simp only [middleRows7,middleMatrix7,hi,Sum.elim_inr]
    have hh := bank_column_readback (bank7OK i) (bank7S i) middleD7
      (bank7E i) (bank7Order i) x j
    dsimp only at hh
    rw [bank7_owner] at hh
    have hm : (markRows (b:=71) ownMiddle7).map (eval x) =
        labels (middleRaw x) ownMiddle7 := by
      funext i k
      change eval x (rawPoly (ownMiddle7 i) k) = x (ownMiddle7 i,k)
      simp only [rawPoly,eval_X]
    change vecMul _ ((polyHead (s:=43) (b:=71) middleD7 (markRows ownMiddle7)).map (eval x)) = _
    rw [eval_polyHead,hm]
    exact hh

#print axioms middle7_local
#print axioms middleRows7_project
end
end RectangularH3.SmallWide.Paired186.Ordinary
