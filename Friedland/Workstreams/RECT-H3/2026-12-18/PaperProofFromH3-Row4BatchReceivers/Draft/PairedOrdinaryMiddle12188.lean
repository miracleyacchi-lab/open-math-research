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

def midUnitSlots12 (i : Fin 28) : Fin 45 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27] : Array (Fin 45))[i.val]!
def bankSlots12 (i : Fin 17) : Fin 45 := (#[28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] : Array (Fin 45))[i.val]!
def decodeMiddle12 (i : Fin 45) : Fin 28 ⊕ Fin 17 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inr 9,.inr 10,.inr 11,.inr 12,.inr 13,.inr 14,.inr 15,.inr 16] : Array (Fin 28 ⊕ Fin 17))[i.val]!

theorem middle12_slot_readback (i : Fin 45) :
    Sum.elim midUnitSlots12 bankSlots12 (decodeMiddle12 i)=i := by
  fin_cases i <;> decide +kernel

def unit12MiddleLabels (i : Fin 28) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,445,388]
  | 1 => [11,12,13,14,15,16,17,18,19,20,21,431,430,432,433,434,435,436,437,438,439,440,441,442,443,444,445,389]
  | 2 => [22,23,24,25,26,27,28,29,30,31,32,432,430,431,433,434,435,436,437,438,439,440,441,442,443,444,445,390]
  | 3 => [33,34,35,36,37,38,39,40,41,42,43,433,430,431,432,434,435,436,437,438,439,440,441,442,443,444,445,391]
  | 4 => [44,45,46,47,48,49,50,51,52,53,54,434,430,431,432,433,435,436,437,438,439,440,441,442,443,444,445,392]
  | 5 => [55,56,57,58,59,60,61,62,63,64,65,435,430,431,432,433,434,436,437,438,439,440,441,442,443,444,445,393]
  | 6 => [66,67,68,69,70,71,72,73,74,75,76,436,430,431,432,433,434,435,437,438,439,440,441,442,443,444,445,394]
  | 7 => [77,78,79,80,81,82,83,84,85,86,87,437,430,431,432,433,434,435,436,438,439,440,441,442,443,444,445,395]
  | 8 => [88,89,90,91,92,93,94,95,96,97,98,438,430,431,432,433,434,435,436,437,439,440,441,442,443,444,445,396]
  | 9 => [99,100,101,102,103,104,105,106,107,108,109,439,430,431,432,433,434,435,436,437,438,440,441,442,443,444,445,397]
  | 10 => [110,111,112,113,114,115,116,117,118,119,120,440,430,431,432,433,434,435,436,437,438,439,441,442,443,444,445,398]
  | 11 => [121,122,123,124,125,126,127,128,129,130,131,441,430,431,432,433,434,435,436,437,438,439,440,442,443,444,445,399]
  | 12 => [132,133,134,135,136,137,138,139,140,141,142,442,430,431,432,433,434,435,436,437,438,439,440,441,443,444,445,400]
  | 13 => [143,144,145,146,147,148,149,150,151,152,153,443,430,431,432,433,434,435,436,437,438,439,440,441,442,444,445,401]
  | 14 => [154,155,156,157,158,159,160,161,162,163,164,444,430,431,432,433,434,435,436,437,438,439,440,441,442,443,445,402]
  | 15 => [165,166,167,168,169,170,171,172,173,174,175,445,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,403]
  | 16 => [176,177,178,179,180,181,182,183,184,185,186,446,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,404]
  | 17 => [187,188,189,190,191,192,193,194,195,196,197,447,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,405]
  | 18 => [198,199,200,201,202,203,204,205,206,207,208,448,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,406]
  | 19 => [209,210,211,212,213,214,215,216,217,218,219,449,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,407]
  | 20 => [220,221,222,223,224,225,226,227,228,229,230,450,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,408]
  | 21 => [231,232,233,234,235,236,237,238,239,240,241,451,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,409]
  | 22 => [242,243,244,245,246,247,248,249,250,251,252,452,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,410]
  | 23 => [253,254,255,256,257,258,259,260,261,262,263,453,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,411]
  | 24 => [264,265,266,267,268,269,270,271,272,273,274,454,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,412]
  | 25 => [275,276,277,278,279,280,281,282,283,284,285,455,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,413]
  | 26 => [286,287,288,289,290,291,292,293,294,295,296,456,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,414]
  | 27 => [297,298,299,300,301,302,303,304,305,306,307,457,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,415]
  | _ => default

def bank12 (i : Fin 17) : BankSpec :=
  match i.val with
  | 0 => ⟨430,473,516,28,[28],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14],[308,309,310,311,312,313,314,315,316,317,318,416],[]⟩
  | 1 => ⟨430,473,516,28,[29,28],[1,2,3,4,5,6,7,8,9,10,11,12,13,14],[319,320,321,322,323,324,325,326,327,328,329,417],[]⟩
  | 2 => ⟨430,473,516,28,[30,28,29],[2,3,4,5,6,7,8,9,10,11,12,13,14],[330,331,332,333,334,335,336,337,338,339,340,418],[]⟩
  | 3 => ⟨430,473,516,28,[31,28,29,30],[3,4,5,6,7,8,9,10,11,12,13,14],[341,342,343,344,345,346,347,348,349,350,351,419],[]⟩
  | 4 => ⟨430,473,516,28,[32,28,29,30,31],[4,5,6,7,8,9,10,11,12,13,14],[352,353,354,355,356,357,358,359,360,361,362,420],[]⟩
  | 5 => ⟨430,473,516,28,[33,28,29,30,31,32],[5,6,7,8,9,10,11,12,13,14],[363,364,365,366,367,368,369,370,371,372,373,421],[]⟩
  | 6 => ⟨430,473,516,28,[34,28,29,30,31,32,33],[6,7,8,9,10,11,12,13,14],[374,375,376,377,378,379,380,381,382,383,384,422],[]⟩
  | 7 => ⟨430,473,516,28,[35,28,29,30,31,32,33,34],[7,8,9,10,11,12,13,14],[385,386,559,560,561,562,563,564,565,566,567,423],[]⟩
  | 8 => ⟨430,473,516,28,[36,28,29,30,31,32,33,34,35],[8,9,10,11,12,13,14],[568,569,570,571,572,573,574,575,576,577,578,579],[]⟩
  | 9 => ⟨430,473,516,28,[37,28,29,30,31,32,33,34,35,36],[9,10,11,12,13,14],[580,581,582,583,584,585,586,587,588,589,590,591],[]⟩
  | 10 => ⟨430,473,516,28,[42,28,29,30,31,32,33,34,35,36,37],[14],[592,593,594,595,596,597,598,599,600,601,602,603,604,605,606,387],[]⟩
  | 11 => ⟨387,430,516,28,[39,37,38],[11,12,13,14],[607,608,609,610,611,612,613,614,615,616],[38,28,29,30,31,32,33,34,35,36,37]⟩
  | 12 => ⟨387,430,516,28,[40,37,38,39],[12,13,14],[617,618,619,620,621,622,623,624,625,626],[39,28,29,30,31,32,33,34,35,36,37]⟩
  | 13 => ⟨387,430,516,28,[41,37,38,39,40],[13,14],[627,628,629,630,631,632,633,634,635,636],[40,28,29,30,31,32,33,34,35,36,37]⟩
  | 14 => ⟨387,430,516,28,[42,37,38,39,40,41],[14],[637,638,639,640,641,642,643,644,645,646],[41,28,29,30,31,32,33,34,35,36,37]⟩
  | 15 => ⟨387,430,516,28,[37],[9,10,11,12,13,14],[647,648,649,650,651,652,653,654,655,656,657,658,659,660,661,662,663,664,665,666,667],[]⟩
  | 16 => ⟨387,430,516,28,[38,37],[10,11,12,13,14],[668,669,670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def bank12ReceiptOrder (i : Fin 17) : List ℕ :=
  match i.val with
  | 0 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 1 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 2 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 3 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 4 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 5 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 6 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 7 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 8 => [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11]
  | 9 => [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11]
  | 10 => [15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,27]
  | 11 => [21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
  | 12 => [21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
  | 13 => [21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
  | 14 => [21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
  | 15 => [21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
  | 16 => [21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
  | _ => default


def ownMiddle12 : Fin 43 ↪ Fin 689 := lab roster 12

theorem ownMiddle12_val (i : Fin 43) : (ownMiddle12 i).val=516+i.val := rfl

set_option maxHeartbeats 1500000 in
theorem unit12OK (i : Fin 28) : UnitListOK 689 516 43 28 (unit12MiddleLabels i) := by
  fin_cases i <;> constructor <;> decide +kernel

def midUnit12 : UnitBlock (I:=Fin 28) (b:=71) ownMiddle12 :=
  listedUnitBlock ownMiddle12 ownMiddle12_val unit12MiddleLabels unit12OK

def bank12Donor (i : Fin 17) : Fin 16 :=
  (#[10,10,10,10,10,10,10,10,10,10,10,9,9,9,9,9,9] : Array (Fin 16))[i.val]!

abbrev bank12Owner (i : Fin 17) := mass (bank12Donor i)
abbrev bank12Succ (i : Fin 17) := mass (next (bank12Donor i))
abbrev bank12Free (i : Fin 17) := bank12Owner i - (71-bank12Succ i)

set_option maxHeartbeats 2000000 in
theorem bank12OK (i : Fin 17) : BankOK 689 71 (bank12Owner i) (bank12Succ i) 43
    (bank12Free i) (bank12 i) := by
  fin_cases i <;> constructor <;> decide +kernel

theorem bank12ReceiptSize (i : Fin 17) : (bank12ReceiptOrder i).length=28 := by
  fin_cases i <;> decide +kernel

theorem bank12ReceiptNodup (i : Fin 17) : (bank12ReceiptOrder i).Nodup := by
  fin_cases i <;> decide +kernel

theorem bank12ReceiptBound (i : Fin 17) :
    (bank12ReceiptOrder i).all (fun j => j<28)=true := by
  fin_cases i <;> decide +kernel

def bank12Order (i : Fin 17) : BankIndex (bank12 i) ≃ Fin 28 :=
  (bankEquiv (bank12OK i)).trans (receiptOrderEquiv (bank12ReceiptOrder i)
    (bank12ReceiptSize i) (bank12ReceiptNodup i) (bank12ReceiptBound i))

abbrev bank12S (i : Fin 17) := midFramesFor188 12 (next (bank12Donor i))

def bank12E (i : Fin 17) :
    Fin (71-bank12Succ i) ⊕ Fin (bank12Free i) ≃ Fin (bank12Owner i) :=
  finSumFinEquiv.trans (finCongr (bank12OK i).width)

theorem bank12Disj (i : Fin 17) :
    ∀ j k, outPart (bank12S i) j ≠ outPart (midFramesFor188 12 12) k :=
  midFramesFor188_disjoint 12 (next (bank12Donor i)) (by fin_cases i <;> decide +kernel)

theorem bank12_owner (i : Fin 17) :
    (frozenLabels (bank12OK i)).receiver=ownMiddle12 := by
  fin_cases i <;> rfl

theorem bank12_donor (i : Fin 17) :
    (frozenLabels (bank12OK i)).donor=lab roster (bank12Donor i) := by
  fin_cases i <;> rfl

theorem bank12_successor (i : Fin 17) :
    (frozenLabels (bank12OK i)).successor=lab roster (next (bank12Donor i)) := by
  fin_cases i <;> rfl

theorem bank12_core (i : Fin 17) :
    (bank12 i).cutoff=coreWidth (bank12Donor i) := by
  fin_cases i <;> rfl

abbrev middleD12 : Fin 43 ⊕ Fin 28 ≃ Fin 71 := midFramesFor188 12 12

def middleMatrix12 (i : Fin 45) :
    Matrix (Fin 28) (Fin 28) (MvPolynomial (RawVar 689 71) ℂ) :=
  Sum.elim (unitPoly midUnit12 middleD12)
    (fun j => bankMatrix (bank12OK j) (bank12S j) middleD12 (bank12E j)
      (bank12Order j)) (decodeMiddle12 i)

theorem middle12_local (i : Fin 45) :
    ∃ p : RawVar 689 71→ℂ, Function.Surjective
      (((middleMatrix12 i).map (eval p)).mulVec) := by
  cases h : decodeMiddle12 i with
  | inl j =>
    simpa only [middleMatrix12,h,Sum.elim_inl] using unitPoly_local midUnit12 middleD12 j
  | inr j =>
    obtain ⟨p,hp⟩ := bank_matrix_local (bank12OK j) (bank12S j) middleD12
      (bank12E j) (bank12Order j) (bank12Disj j)
    refine ⟨p,?_⟩
    rw [middleMatrix12,h,Sum.elim_inr, hp]
    exact fun v => ⟨v,Matrix.one_mulVec v⟩

def middleRows12 (x : RawVar 689 71 → ℂ) (s : Fin 45) (j : Fin 28) : Coords 71 :=
  Sum.elim (fun i => middleRaw x (midUnit12.labels i j))
    (fun i k => eval x (nestedRow (frozenLabels (bank12OK i))
      (bank12S i) (bank12E i)
      (unitsEmb (bank12OK i)) (survivorsEmb (bank12OK i)) (bank12 i).cutoff
      ((bank12Order i).symm j) k)) (decodeMiddle12 s)

theorem middleRows12_project (x : RawVar 689 71 → ℂ) (s : Fin 45) (j : Fin 28) :
    vecMul (middleRows12 x s j) (middleChart roster (midFramesFor188 12) x 12) =
      ((middleMatrix12 s).map (eval x)).col j := by
  rw [middleChart,middlePoly]
  cases hi : decodeMiddle12 s with
  | inl i =>
    simp only [middleRows12,middleMatrix12,hi,Sum.elim_inl]
    exact (unitPoly_col midUnit12 middleD12 i x j).symm
  | inr i =>
    simp only [middleRows12,middleMatrix12,hi,Sum.elim_inr]
    have hh := bank_column_readback (bank12OK i) (bank12S i) middleD12
      (bank12E i) (bank12Order i) x j
    dsimp only at hh
    rw [bank12_owner] at hh
    have hm : (markRows (b:=71) ownMiddle12).map (eval x) =
        labels (middleRaw x) ownMiddle12 := by
      funext i k
      change eval x (rawPoly (ownMiddle12 i) k) = x (ownMiddle12 i,k)
      simp only [rawPoly,eval_X]
    change vecMul _ ((polyHead (s:=43) (b:=71) middleD12 (markRows ownMiddle12)).map (eval x)) = _
    rw [eval_polyHead,hm]
    exact hh

#print axioms middle12_local
#print axioms middleRows12_project
end
end RectangularH3.SmallWide.Paired186.Ordinary
