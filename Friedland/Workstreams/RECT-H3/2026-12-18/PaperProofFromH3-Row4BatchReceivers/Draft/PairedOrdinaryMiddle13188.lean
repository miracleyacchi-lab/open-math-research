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

def midUnitSlots13 (i : Fin 28) : Fin 45 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27] : Array (Fin 45))[i.val]!
def bankSlots13 (i : Fin 17) : Fin 45 := (#[28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] : Array (Fin 45))[i.val]!
def decodeMiddle13 (i : Fin 45) : Fin 28 ⊕ Fin 17 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inr 9,.inr 10,.inr 11,.inr 12,.inr 13,.inr 14,.inr 15,.inr 16] : Array (Fin 28 ⊕ Fin 17))[i.val]!

theorem middle13_slot_readback (i : Fin 45) :
    Sum.elim midUnitSlots13 bankSlots13 (decodeMiddle13 i)=i := by
  fin_cases i <;> decide +kernel

def unit13MiddleLabels (i : Fin 28) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,488,431]
  | 1 => [11,12,13,14,15,16,17,18,19,20,21,474,473,475,476,477,478,479,480,481,482,483,484,485,486,487,488,432]
  | 2 => [22,23,24,25,26,27,28,29,30,31,32,475,473,474,476,477,478,479,480,481,482,483,484,485,486,487,488,433]
  | 3 => [33,34,35,36,37,38,39,40,41,42,43,476,473,474,475,477,478,479,480,481,482,483,484,485,486,487,488,434]
  | 4 => [44,45,46,47,48,49,50,51,52,53,54,477,473,474,475,476,478,479,480,481,482,483,484,485,486,487,488,435]
  | 5 => [55,56,57,58,59,60,61,62,63,64,65,478,473,474,475,476,477,479,480,481,482,483,484,485,486,487,488,436]
  | 6 => [66,67,68,69,70,71,72,73,74,75,76,479,473,474,475,476,477,478,480,481,482,483,484,485,486,487,488,437]
  | 7 => [77,78,79,80,81,82,83,84,85,86,87,480,473,474,475,476,477,478,479,481,482,483,484,485,486,487,488,438]
  | 8 => [88,89,90,91,92,93,94,95,96,97,98,481,473,474,475,476,477,478,479,480,482,483,484,485,486,487,488,439]
  | 9 => [99,100,101,102,103,104,105,106,107,108,109,482,473,474,475,476,477,478,479,480,481,483,484,485,486,487,488,440]
  | 10 => [110,111,112,113,114,115,116,117,118,119,120,483,473,474,475,476,477,478,479,480,481,482,484,485,486,487,488,441]
  | 11 => [121,122,123,124,125,126,127,128,129,130,131,484,473,474,475,476,477,478,479,480,481,482,483,485,486,487,488,442]
  | 12 => [132,133,134,135,136,137,138,139,140,141,142,485,473,474,475,476,477,478,479,480,481,482,483,484,486,487,488,443]
  | 13 => [143,144,145,146,147,148,149,150,151,152,153,486,473,474,475,476,477,478,479,480,481,482,483,484,485,487,488,444]
  | 14 => [154,155,156,157,158,159,160,161,162,163,164,487,473,474,475,476,477,478,479,480,481,482,483,484,485,486,488,445]
  | 15 => [165,166,167,168,169,170,171,172,173,174,175,488,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,446]
  | 16 => [176,177,178,179,180,181,182,183,184,185,186,489,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,447]
  | 17 => [187,188,189,190,191,192,193,194,195,196,197,490,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,448]
  | 18 => [198,199,200,201,202,203,204,205,206,207,208,491,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,449]
  | 19 => [209,210,211,212,213,214,215,216,217,218,219,492,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,450]
  | 20 => [220,221,222,223,224,225,226,227,228,229,230,493,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,451]
  | 21 => [231,232,233,234,235,236,237,238,239,240,241,494,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,452]
  | 22 => [242,243,244,245,246,247,248,249,250,251,252,495,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,453]
  | 23 => [253,254,255,256,257,258,259,260,261,262,263,496,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,454]
  | 24 => [264,265,266,267,268,269,270,271,272,273,274,497,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,455]
  | 25 => [275,276,277,278,279,280,281,282,283,284,285,498,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,456]
  | 26 => [286,287,288,289,290,291,292,293,294,295,296,499,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,457]
  | 27 => [297,298,299,300,301,302,303,304,305,306,307,500,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,458]
  | _ => default

def bank13 (i : Fin 17) : BankSpec :=
  match i.val with
  | 0 => ⟨473,516,559,28,[28],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14],[308,309,310,311,312,313,314,315,316,317,318,459],[]⟩
  | 1 => ⟨473,516,559,28,[29,28],[1,2,3,4,5,6,7,8,9,10,11,12,13,14],[319,320,321,322,323,324,325,326,327,328,329,460],[]⟩
  | 2 => ⟨473,516,559,28,[30,28,29],[2,3,4,5,6,7,8,9,10,11,12,13,14],[330,331,332,333,334,335,336,337,338,339,340,461],[]⟩
  | 3 => ⟨473,516,559,28,[31,28,29,30],[3,4,5,6,7,8,9,10,11,12,13,14],[341,342,343,344,345,346,347,348,349,350,351,462],[]⟩
  | 4 => ⟨473,516,559,28,[32,28,29,30,31],[4,5,6,7,8,9,10,11,12,13,14],[352,353,354,355,356,357,358,359,360,361,362,463],[]⟩
  | 5 => ⟨473,516,559,28,[33,28,29,30,31,32],[5,6,7,8,9,10,11,12,13,14],[363,364,365,366,367,368,369,370,371,372,373,464],[]⟩
  | 6 => ⟨473,516,559,28,[34,28,29,30,31,32,33],[6,7,8,9,10,11,12,13,14],[374,375,376,377,378,379,380,381,382,383,384,465],[]⟩
  | 7 => ⟨473,516,559,28,[35,28,29,30,31,32,33,34],[7,8,9,10,11,12,13,14],[385,386,387,388,389,390,391,392,393,394,395,466],[]⟩
  | 8 => ⟨473,516,559,28,[36,28,29,30,31,32,33,34,35],[8,9,10,11,12,13,14],[396,397,398,399,400,401,402,403,404,405,406,467],[]⟩
  | 9 => ⟨473,516,559,28,[37,28,29,30,31,32,33,34,35,36],[9,10,11,12,13,14],[407,408,409,410,411,412,413,414,415,416,417,418],[]⟩
  | 10 => ⟨473,516,559,28,[38,28,29,30,31,32,33,34,35,36,37],[10,11,12,13,14],[419,420,421,422,423,424,425,426,427,428,429,602],[]⟩
  | 11 => ⟨473,516,559,28,[41,28,29,30,31,32,33,34,35,36,37,38],[13,14],[603,604,605,606,607,608,609,610,611,472,468,469,470,471],[]⟩
  | 12 => ⟨473,516,559,28,[42,28,29,30,31,32,33,34,35,36,37,38,41],[14],[612,613,614,615,616,617,618,619,620,621,622,623,624,430],[]⟩
  | 13 => ⟨430,473,559,28,[40,38,39],[12,13,14],[625,626,627,628,629,630,631,632,633,634],[39,28,29,30,31,32,33,34,35,36,37,38]⟩
  | 14 => ⟨430,473,559,28,[41,38,39,40],[13,14],[635,636,637,638,639,640,641,642,643,644],[40,28,29,30,31,32,33,34,35,36,37,38]⟩
  | 15 => ⟨430,473,559,28,[38],[10,11,12,13,14],[645,646,647,648,649,650,651,652,653,654,655,656,657,658,659,660,661,662,663,664,665,666],[]⟩
  | 16 => ⟨430,473,559,28,[39,38],[11,12,13,14],[667,668,669,670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def bank13ReceiptOrder (i : Fin 17) : List ℕ :=
  match i.val with
  | 0 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 1 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 2 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 3 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 4 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 5 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 6 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 7 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 8 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 9 => [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11]
  | 10 => [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11]
  | 11 => [9,10,11,12,13,14,15,16,17,18,19,20,21,22,0,1,2,3,4,5,6,7,8,23,24,25,26,27]
  | 12 => [13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,11,12,27]
  | 13 => [22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]
  | 14 => [22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]
  | 15 => [22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]
  | 16 => [22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]
  | _ => default


def ownMiddle13 : Fin 43 ↪ Fin 689 := lab roster 13

theorem ownMiddle13_val (i : Fin 43) : (ownMiddle13 i).val=559+i.val := rfl

set_option maxHeartbeats 1500000 in
theorem unit13OK (i : Fin 28) : UnitListOK 689 559 43 28 (unit13MiddleLabels i) := by
  fin_cases i <;> constructor <;> decide +kernel

def midUnit13 : UnitBlock (I:=Fin 28) (b:=71) ownMiddle13 :=
  listedUnitBlock ownMiddle13 ownMiddle13_val unit13MiddleLabels unit13OK

def bank13Donor (i : Fin 17) : Fin 16 :=
  (#[11,11,11,11,11,11,11,11,11,11,11,11,11,10,10,10,10] : Array (Fin 16))[i.val]!

abbrev bank13Owner (i : Fin 17) := mass (bank13Donor i)
abbrev bank13Succ (i : Fin 17) := mass (next (bank13Donor i))
abbrev bank13Free (i : Fin 17) := bank13Owner i - (71-bank13Succ i)

set_option maxHeartbeats 2000000 in
theorem bank13OK (i : Fin 17) : BankOK 689 71 (bank13Owner i) (bank13Succ i) 43
    (bank13Free i) (bank13 i) := by
  fin_cases i <;> constructor <;> decide +kernel

theorem bank13ReceiptSize (i : Fin 17) : (bank13ReceiptOrder i).length=28 := by
  fin_cases i <;> decide +kernel

theorem bank13ReceiptNodup (i : Fin 17) : (bank13ReceiptOrder i).Nodup := by
  fin_cases i <;> decide +kernel

theorem bank13ReceiptBound (i : Fin 17) :
    (bank13ReceiptOrder i).all (fun j => j<28)=true := by
  fin_cases i <;> decide +kernel

def bank13Order (i : Fin 17) : BankIndex (bank13 i) ≃ Fin 28 :=
  (bankEquiv (bank13OK i)).trans (receiptOrderEquiv (bank13ReceiptOrder i)
    (bank13ReceiptSize i) (bank13ReceiptNodup i) (bank13ReceiptBound i))

abbrev bank13S (i : Fin 17) := midFramesFor188 13 (next (bank13Donor i))

def bank13E (i : Fin 17) :
    Fin (71-bank13Succ i) ⊕ Fin (bank13Free i) ≃ Fin (bank13Owner i) :=
  finSumFinEquiv.trans (finCongr (bank13OK i).width)

theorem bank13Disj (i : Fin 17) :
    ∀ j k, outPart (bank13S i) j ≠ outPart (midFramesFor188 13 13) k :=
  midFramesFor188_disjoint 13 (next (bank13Donor i)) (by fin_cases i <;> decide +kernel)

theorem bank13_owner (i : Fin 17) :
    (frozenLabels (bank13OK i)).receiver=ownMiddle13 := by
  fin_cases i <;> rfl

theorem bank13_donor (i : Fin 17) :
    (frozenLabels (bank13OK i)).donor=lab roster (bank13Donor i) := by
  fin_cases i <;> rfl

theorem bank13_successor (i : Fin 17) :
    (frozenLabels (bank13OK i)).successor=lab roster (next (bank13Donor i)) := by
  fin_cases i <;> rfl

theorem bank13_core (i : Fin 17) :
    (bank13 i).cutoff=coreWidth (bank13Donor i) := by
  fin_cases i <;> rfl

abbrev middleD13 : Fin 43 ⊕ Fin 28 ≃ Fin 71 := midFramesFor188 13 13

def middleMatrix13 (i : Fin 45) :
    Matrix (Fin 28) (Fin 28) (MvPolynomial (RawVar 689 71) ℂ) :=
  Sum.elim (unitPoly midUnit13 middleD13)
    (fun j => bankMatrix (bank13OK j) (bank13S j) middleD13 (bank13E j)
      (bank13Order j)) (decodeMiddle13 i)

theorem middle13_local (i : Fin 45) :
    ∃ p : RawVar 689 71→ℂ, Function.Surjective
      (((middleMatrix13 i).map (eval p)).mulVec) := by
  cases h : decodeMiddle13 i with
  | inl j =>
    simpa only [middleMatrix13,h,Sum.elim_inl] using unitPoly_local midUnit13 middleD13 j
  | inr j =>
    obtain ⟨p,hp⟩ := bank_matrix_local (bank13OK j) (bank13S j) middleD13
      (bank13E j) (bank13Order j) (bank13Disj j)
    refine ⟨p,?_⟩
    rw [middleMatrix13,h,Sum.elim_inr, hp]
    exact fun v => ⟨v,Matrix.one_mulVec v⟩

def middleRows13 (x : RawVar 689 71 → ℂ) (s : Fin 45) (j : Fin 28) : Coords 71 :=
  Sum.elim (fun i => middleRaw x (midUnit13.labels i j))
    (fun i k => eval x (nestedRow (frozenLabels (bank13OK i))
      (bank13S i) (bank13E i)
      (unitsEmb (bank13OK i)) (survivorsEmb (bank13OK i)) (bank13 i).cutoff
      ((bank13Order i).symm j) k)) (decodeMiddle13 s)

theorem middleRows13_project (x : RawVar 689 71 → ℂ) (s : Fin 45) (j : Fin 28) :
    vecMul (middleRows13 x s j) (middleChart roster (midFramesFor188 13) x 13) =
      ((middleMatrix13 s).map (eval x)).col j := by
  rw [middleChart,middlePoly]
  cases hi : decodeMiddle13 s with
  | inl i =>
    simp only [middleRows13,middleMatrix13,hi,Sum.elim_inl]
    exact (unitPoly_col midUnit13 middleD13 i x j).symm
  | inr i =>
    simp only [middleRows13,middleMatrix13,hi,Sum.elim_inr]
    have hh := bank_column_readback (bank13OK i) (bank13S i) middleD13
      (bank13E i) (bank13Order i) x j
    dsimp only at hh
    rw [bank13_owner] at hh
    have hm : (markRows (b:=71) ownMiddle13).map (eval x) =
        labels (middleRaw x) ownMiddle13 := by
      funext i k
      change eval x (rawPoly (ownMiddle13 i) k) = x (ownMiddle13 i,k)
      simp only [rawPoly,eval_X]
    change vecMul _ ((polyHead (s:=43) (b:=71) middleD13 (markRows ownMiddle13)).map (eval x)) = _
    rw [eval_polyHead,hm]
    exact hh

#print axioms middle13_local
#print axioms middleRows13_project
end
end RectangularH3.SmallWide.Paired186.Ordinary
