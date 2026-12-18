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

def midUnitSlots14 (i : Fin 28) : Fin 45 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27] : Array (Fin 45))[i.val]!
def bankSlots14 (i : Fin 17) : Fin 45 := (#[28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] : Array (Fin 45))[i.val]!
def decodeMiddle14 (i : Fin 45) : Fin 28 ⊕ Fin 17 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inr 9,.inr 10,.inr 11,.inr 12,.inr 13,.inr 14,.inr 15,.inr 16] : Array (Fin 28 ⊕ Fin 17))[i.val]!

theorem middle14_slot_readback (i : Fin 45) :
    Sum.elim midUnitSlots14 bankSlots14 (decodeMiddle14 i)=i := by
  fin_cases i <;> decide +kernel

def unit14MiddleLabels (i : Fin 28) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,516,517,518,519,520,521,522,523,524,525,526,527,528,529,530,531,514,512,513]
  | 1 => [9,10,11,12,13,14,15,16,17,517,516,518,519,520,521,522,523,524,525,526,527,528,529,530,531,515,512,513]
  | 2 => [18,19,20,21,22,23,24,25,26,27,28,518,516,517,519,520,521,522,523,524,525,526,527,528,529,530,531,473]
  | 3 => [29,30,31,32,33,34,35,36,37,38,39,519,516,517,518,520,521,522,523,524,525,526,527,528,529,530,531,474]
  | 4 => [40,41,42,43,44,45,46,47,48,49,50,520,516,517,518,519,521,522,523,524,525,526,527,528,529,530,531,475]
  | 5 => [51,52,53,54,55,56,57,58,59,60,61,521,516,517,518,519,520,522,523,524,525,526,527,528,529,530,531,476]
  | 6 => [62,63,64,65,66,67,68,69,70,71,72,522,516,517,518,519,520,521,523,524,525,526,527,528,529,530,531,477]
  | 7 => [73,74,75,76,77,78,79,80,81,82,83,523,516,517,518,519,520,521,522,524,525,526,527,528,529,530,531,478]
  | 8 => [84,85,86,87,88,89,90,91,92,93,94,524,516,517,518,519,520,521,522,523,525,526,527,528,529,530,531,479]
  | 9 => [95,96,97,98,99,100,101,102,103,104,105,525,516,517,518,519,520,521,522,523,524,526,527,528,529,530,531,480]
  | 10 => [106,107,108,109,110,111,112,113,114,115,116,526,516,517,518,519,520,521,522,523,524,525,527,528,529,530,531,481]
  | 11 => [117,118,119,120,121,122,123,124,125,126,127,527,516,517,518,519,520,521,522,523,524,525,526,528,529,530,531,482]
  | 12 => [128,129,130,131,132,133,134,135,136,137,138,528,516,517,518,519,520,521,522,523,524,525,526,527,529,530,531,483]
  | 13 => [139,140,141,142,143,144,145,146,147,148,149,529,516,517,518,519,520,521,522,523,524,525,526,527,528,530,531,484]
  | 14 => [150,151,152,153,154,155,156,157,158,159,160,530,516,517,518,519,520,521,522,523,524,525,526,527,528,529,531,485]
  | 15 => [161,162,163,164,165,166,167,168,169,170,171,531,516,517,518,519,520,521,522,523,524,525,526,527,528,529,530,486]
  | 16 => [172,173,174,175,176,177,178,179,180,181,182,532,516,517,518,519,520,521,522,523,524,525,526,527,528,529,530,487]
  | 17 => [183,184,185,186,187,188,189,190,191,192,193,533,516,517,518,519,520,521,522,523,524,525,526,527,528,529,530,488]
  | 18 => [194,195,196,197,198,199,200,201,202,203,204,534,516,517,518,519,520,521,522,523,524,525,526,527,528,529,530,489]
  | 19 => [205,206,207,208,209,210,211,212,213,214,215,535,516,517,518,519,520,521,522,523,524,525,526,527,528,529,530,490]
  | 20 => [216,217,218,219,220,221,222,223,224,225,226,536,516,517,518,519,520,521,522,523,524,525,526,527,528,529,530,491]
  | 21 => [227,228,229,230,231,232,233,234,235,236,237,537,516,517,518,519,520,521,522,523,524,525,526,527,528,529,530,492]
  | 22 => [238,239,240,241,242,243,244,245,246,247,248,538,516,517,518,519,520,521,522,523,524,525,526,527,528,529,530,493]
  | 23 => [249,250,251,252,253,254,255,256,257,258,259,539,516,517,518,519,520,521,522,523,524,525,526,527,528,529,530,494]
  | 24 => [260,261,262,263,264,265,266,267,268,269,270,540,516,517,518,519,520,521,522,523,524,525,526,527,528,529,530,495]
  | 25 => [271,272,273,274,275,276,277,278,279,280,281,541,516,517,518,519,520,521,522,523,524,525,526,527,528,529,530,496]
  | 26 => [282,283,284,285,286,287,288,289,290,291,292,542,516,517,518,519,520,521,522,523,524,525,526,527,528,529,530,497]
  | 27 => [293,294,295,296,297,298,299,300,301,302,303,543,516,517,518,519,520,521,522,523,524,525,526,527,528,529,530,498]
  | _ => default

def bank14 (i : Fin 17) : BankSpec :=
  match i.val with
  | 0 => ⟨516,559,602,28,[28],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14],[304,305,306,307,308,309,310,311,312,313,314,499],[]⟩
  | 1 => ⟨516,559,602,28,[29,28],[1,2,3,4,5,6,7,8,9,10,11,12,13,14],[315,316,317,318,319,320,321,322,323,324,325,500],[]⟩
  | 2 => ⟨516,559,602,28,[30,28,29],[2,3,4,5,6,7,8,9,10,11,12,13,14],[326,327,328,329,330,331,332,333,334,335,336,501],[]⟩
  | 3 => ⟨516,559,602,28,[31,28,29,30],[3,4,5,6,7,8,9,10,11,12,13,14],[337,338,339,340,341,342,343,344,345,346,347,502],[]⟩
  | 4 => ⟨516,559,602,28,[32,28,29,30,31],[4,5,6,7,8,9,10,11,12,13,14],[348,349,350,351,352,353,354,355,356,357,358,503],[]⟩
  | 5 => ⟨516,559,602,28,[33,28,29,30,31,32],[5,6,7,8,9,10,11,12,13,14],[359,360,361,362,363,364,365,366,367,368,369,504],[]⟩
  | 6 => ⟨516,559,602,28,[34,28,29,30,31,32,33],[6,7,8,9,10,11,12,13,14],[370,371,372,373,374,375,376,377,378,379,380,505],[]⟩
  | 7 => ⟨516,559,602,28,[35,28,29,30,31,32,33,34],[7,8,9,10,11,12,13,14],[381,382,383,384,385,386,387,388,389,390,391,506],[]⟩
  | 8 => ⟨516,559,602,28,[36,28,29,30,31,32,33,34,35],[8,9,10,11,12,13,14],[392,393,394,395,396,397,398,399,400,401,402,507],[]⟩
  | 9 => ⟨516,559,602,28,[37,28,29,30,31,32,33,34,35,36],[9,10,11,12,13,14],[403,404,405,406,407,408,409,410,411,412,413,508],[]⟩
  | 10 => ⟨516,559,602,28,[38,28,29,30,31,32,33,34,35,36,37],[10,11,12,13,14],[414,415,416,417,418,419,420,421,422,423,424,509],[]⟩
  | 11 => ⟨516,559,602,28,[39,28,29,30,31,32,33,34,35,36,37,38],[11,12,13,14],[425,426,427,428,429,430,431,432,433,434,435,510],[]⟩
  | 12 => ⟨516,559,602,28,[40,28,29,30,31,32,33,34,35,36,37,38,39],[12,13,14],[436,437,438,439,440,441,442,443,444,445,446,511],[]⟩
  | 13 => ⟨516,559,602,28,[41,28,29,30,31,32,33,34,35,36,37,38,39,40],[13,14],[447,448,449,450,451,452,453,454,455,456,457,458],[]⟩
  | 14 => ⟨516,559,602,28,[42,28,29,30,31,32,33,34,35,36,37,38,39,40,41],[14],[459,460,461,462,463,464,465,466,467,468,469,470],[]⟩
  | 15 => ⟨473,516,602,28,[39],[11,12,13,14],[471,472,645,646,647,648,649,650,651,652,653,654,655,656,657,658,659,660,661,662,663,664,665],[]⟩
  | 16 => ⟨473,516,602,28,[40,39],[12,13,14],[666,667,668,669,670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def bank14ReceiptOrder (i : Fin 17) : List ℕ :=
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
  | 9 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 10 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 11 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 12 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 13 => [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11]
  | 14 => [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11]
  | 15 => [23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22]
  | 16 => [23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22]
  | _ => default


def ownMiddle14 : Fin 43 ↪ Fin 689 := lab roster 14

theorem ownMiddle14_val (i : Fin 43) : (ownMiddle14 i).val=602+i.val := rfl

set_option maxHeartbeats 1500000 in
theorem unit14OK (i : Fin 28) : UnitListOK 689 602 43 28 (unit14MiddleLabels i) := by
  fin_cases i <;> constructor <;> decide +kernel

def midUnit14 : UnitBlock (I:=Fin 28) (b:=71) ownMiddle14 :=
  listedUnitBlock ownMiddle14 ownMiddle14_val unit14MiddleLabels unit14OK

def bank14Donor (i : Fin 17) : Fin 16 :=
  (#[12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,11,11] : Array (Fin 16))[i.val]!

abbrev bank14Owner (i : Fin 17) := mass (bank14Donor i)
abbrev bank14Succ (i : Fin 17) := mass (next (bank14Donor i))
abbrev bank14Free (i : Fin 17) := bank14Owner i - (71-bank14Succ i)

set_option maxHeartbeats 2000000 in
theorem bank14OK (i : Fin 17) : BankOK 689 71 (bank14Owner i) (bank14Succ i) 43
    (bank14Free i) (bank14 i) := by
  fin_cases i <;> constructor <;> decide +kernel

theorem bank14ReceiptSize (i : Fin 17) : (bank14ReceiptOrder i).length=28 := by
  fin_cases i <;> decide +kernel

theorem bank14ReceiptNodup (i : Fin 17) : (bank14ReceiptOrder i).Nodup := by
  fin_cases i <;> decide +kernel

theorem bank14ReceiptBound (i : Fin 17) :
    (bank14ReceiptOrder i).all (fun j => j<28)=true := by
  fin_cases i <;> decide +kernel

def bank14Order (i : Fin 17) : BankIndex (bank14 i) ≃ Fin 28 :=
  (bankEquiv (bank14OK i)).trans (receiptOrderEquiv (bank14ReceiptOrder i)
    (bank14ReceiptSize i) (bank14ReceiptNodup i) (bank14ReceiptBound i))

abbrev bank14S (i : Fin 17) := midFramesFor188 14 (next (bank14Donor i))

def bank14E (i : Fin 17) :
    Fin (71-bank14Succ i) ⊕ Fin (bank14Free i) ≃ Fin (bank14Owner i) :=
  finSumFinEquiv.trans (finCongr (bank14OK i).width)

theorem bank14Disj (i : Fin 17) :
    ∀ j k, outPart (bank14S i) j ≠ outPart (midFramesFor188 14 14) k :=
  midFramesFor188_disjoint 14 (next (bank14Donor i)) (by fin_cases i <;> decide +kernel)

theorem bank14_owner (i : Fin 17) :
    (frozenLabels (bank14OK i)).receiver=ownMiddle14 := by
  fin_cases i <;> rfl

theorem bank14_donor (i : Fin 17) :
    (frozenLabels (bank14OK i)).donor=lab roster (bank14Donor i) := by
  fin_cases i <;> rfl

theorem bank14_successor (i : Fin 17) :
    (frozenLabels (bank14OK i)).successor=lab roster (next (bank14Donor i)) := by
  fin_cases i <;> rfl

theorem bank14_core (i : Fin 17) :
    (bank14 i).cutoff=coreWidth (bank14Donor i) := by
  fin_cases i <;> rfl

abbrev middleD14 : Fin 43 ⊕ Fin 28 ≃ Fin 71 := midFramesFor188 14 14

def middleMatrix14 (i : Fin 45) :
    Matrix (Fin 28) (Fin 28) (MvPolynomial (RawVar 689 71) ℂ) :=
  Sum.elim (unitPoly midUnit14 middleD14)
    (fun j => bankMatrix (bank14OK j) (bank14S j) middleD14 (bank14E j)
      (bank14Order j)) (decodeMiddle14 i)

theorem middle14_local (i : Fin 45) :
    ∃ p : RawVar 689 71→ℂ, Function.Surjective
      (((middleMatrix14 i).map (eval p)).mulVec) := by
  cases h : decodeMiddle14 i with
  | inl j =>
    simpa only [middleMatrix14,h,Sum.elim_inl] using unitPoly_local midUnit14 middleD14 j
  | inr j =>
    obtain ⟨p,hp⟩ := bank_matrix_local (bank14OK j) (bank14S j) middleD14
      (bank14E j) (bank14Order j) (bank14Disj j)
    refine ⟨p,?_⟩
    rw [middleMatrix14,h,Sum.elim_inr, hp]
    exact fun v => ⟨v,Matrix.one_mulVec v⟩

def middleRows14 (x : RawVar 689 71 → ℂ) (s : Fin 45) (j : Fin 28) : Coords 71 :=
  Sum.elim (fun i => middleRaw x (midUnit14.labels i j))
    (fun i k => eval x (nestedRow (frozenLabels (bank14OK i))
      (bank14S i) (bank14E i)
      (unitsEmb (bank14OK i)) (survivorsEmb (bank14OK i)) (bank14 i).cutoff
      ((bank14Order i).symm j) k)) (decodeMiddle14 s)

theorem middleRows14_project (x : RawVar 689 71 → ℂ) (s : Fin 45) (j : Fin 28) :
    vecMul (middleRows14 x s j) (middleChart roster (midFramesFor188 14) x 14) =
      ((middleMatrix14 s).map (eval x)).col j := by
  rw [middleChart,middlePoly]
  cases hi : decodeMiddle14 s with
  | inl i =>
    simp only [middleRows14,middleMatrix14,hi,Sum.elim_inl]
    exact (unitPoly_col midUnit14 middleD14 i x j).symm
  | inr i =>
    simp only [middleRows14,middleMatrix14,hi,Sum.elim_inr]
    have hh := bank_column_readback (bank14OK i) (bank14S i) middleD14
      (bank14E i) (bank14Order i) x j
    dsimp only at hh
    rw [bank14_owner] at hh
    have hm : (markRows (b:=71) ownMiddle14).map (eval x) =
        labels (middleRaw x) ownMiddle14 := by
      funext i k
      change eval x (rawPoly (ownMiddle14 i) k) = x (ownMiddle14 i,k)
      simp only [rawPoly,eval_X]
    change vecMul _ ((polyHead (s:=43) (b:=71) middleD14 (markRows ownMiddle14)).map (eval x)) = _
    rw [eval_polyHead,hm]
    exact hh

#print axioms middle14_local
#print axioms middleRows14_project
end
end RectangularH3.SmallWide.Paired186.Ordinary
