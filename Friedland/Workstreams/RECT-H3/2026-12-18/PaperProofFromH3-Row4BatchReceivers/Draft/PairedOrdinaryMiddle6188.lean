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

def midUnitSlots6 (i : Fin 30) : Fin 45 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,40,41] : Array (Fin 45))[i.val]!
def bankSlots6 (i : Fin 15) : Fin 45 := (#[13,14,15,16,17,18,19,35,36,37,38,39,42,43,44] : Array (Fin 45))[i.val]!
def decodeMiddle6 (i : Fin 45) : Fin 30 ⊕ Fin 15 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inr 7,.inr 8,.inr 9,.inr 10,.inr 11,.inl 28,.inl 29,.inr 12,.inr 13,.inr 14] : Array (Fin 30 ⊕ Fin 15))[i.val]!

theorem middle6_slot_readback (i : Fin 45) :
    Sum.elim midUnitSlots6 bankSlots6 (decodeMiddle6 i)=i := by
  fin_cases i <;> decide +kernel

def unit6MiddleLabels (i : Fin 30) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,131]
  | 1 => [11,12,13,14,15,16,17,18,19,20,21,173,172,174,175,176,177,178,179,180,181,182,183,184,185,186,187,132]
  | 2 => [22,23,24,25,26,27,28,29,30,31,32,174,172,173,175,176,177,178,179,180,181,182,183,184,185,186,187,133]
  | 3 => [33,34,35,36,37,38,39,40,41,42,43,175,172,173,174,176,177,178,179,180,181,182,183,184,185,186,187,134]
  | 4 => [44,45,46,47,48,49,50,51,52,53,54,176,172,173,174,175,177,178,179,180,181,182,183,184,185,186,187,135]
  | 5 => [55,56,57,58,59,60,61,62,63,64,65,177,172,173,174,175,176,178,179,180,181,182,183,184,185,186,187,136]
  | 6 => [66,67,68,69,70,71,72,73,74,75,76,178,172,173,174,175,176,177,179,180,181,182,183,184,185,186,187,137]
  | 7 => [77,78,79,80,81,82,83,84,85,86,87,179,172,173,174,175,176,177,178,180,181,182,183,184,185,186,187,138]
  | 8 => [88,89,90,91,92,93,94,95,96,97,98,180,172,173,174,175,176,177,178,179,181,182,183,184,185,186,187,139]
  | 9 => [99,100,101,102,103,104,105,106,107,108,109,181,172,173,174,175,176,177,178,179,180,182,183,184,185,186,187,140]
  | 10 => [110,111,112,113,114,115,116,117,118,119,120,182,172,173,174,175,176,177,178,179,180,181,183,184,185,186,187,141]
  | 11 => [121,122,123,124,125,126,127,128,301,302,303,183,172,173,174,175,176,177,178,179,180,181,182,184,185,186,187,157]
  | 12 => [304,305,306,307,308,309,310,311,312,313,314,184,172,173,174,175,176,177,178,179,180,181,182,183,185,186,187,158]
  | 13 => [395,396,397,398,399,400,401,402,403,404,405,185,172,173,174,175,176,177,178,179,180,181,182,183,184,143,142,144]
  | 14 => [406,407,408,409,410,411,412,413,414,415,416,186,172,173,174,175,176,177,178,179,180,181,182,183,184,144,142,143]
  | 15 => [417,418,419,420,421,422,423,424,425,426,427,187,172,173,174,175,176,177,178,179,180,181,182,183,184,145,142,143]
  | 16 => [428,429,430,431,432,433,434,435,436,437,438,188,172,173,174,175,176,177,178,179,180,181,182,183,184,146,142,143]
  | 17 => [439,440,441,442,443,444,445,446,447,448,449,189,172,173,174,175,176,177,178,179,180,181,182,183,184,147,142,143]
  | 18 => [450,451,452,453,454,455,456,457,458,459,460,190,172,173,174,175,176,177,178,179,180,181,182,183,184,148,142,143]
  | 19 => [461,462,463,464,465,466,467,468,469,470,471,191,172,173,174,175,176,177,178,179,180,181,182,183,184,149,142,143]
  | 20 => [472,473,474,475,476,477,478,479,480,481,482,192,172,173,174,175,176,177,178,179,180,181,182,183,184,150,142,143]
  | 21 => [483,484,485,486,487,488,489,490,491,492,493,193,172,173,174,175,176,177,178,179,180,181,182,183,184,151,142,143]
  | 22 => [494,495,496,497,498,499,500,501,502,503,504,194,172,173,174,175,176,177,178,179,180,181,182,183,184,152,142,143]
  | 23 => [505,506,507,508,509,510,511,512,513,514,515,195,172,173,174,175,176,177,178,179,180,181,182,183,184,153,142,143]
  | 24 => [516,517,518,519,520,521,522,523,524,525,526,196,172,173,174,175,176,177,178,179,180,181,182,183,184,154,142,143]
  | 25 => [527,528,529,530,531,532,533,534,535,536,537,197,172,173,174,175,176,177,178,179,180,181,182,183,184,155,142,143]
  | 26 => [538,539,540,541,542,543,544,545,546,547,548,198,172,173,174,175,176,177,178,179,180,181,182,183,184,156,142,143]
  | 27 => [549,550,551,552,553,554,555,556,557,558,559,560,561,199,172,173,174,175,176,177,178,179,180,181,182,183,184,129]
  | 28 => [613,614,615,616,617,618,619,620,621,622,623,624,213,200,201,202,203,204,205,207,170,163,164,165,166,167,168,169]
  | 29 => [625,626,627,628,629,630,631,632,633,634,635,636,637,638,639,640,641,214,200,201,202,203,204,205,207,142,143,144]
  | _ => default

def bank6 (i : Fin 15) : BankSpec :=
  match i.val with
  | 0 => ⟨172,215,258,28,[28],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14],[315,316,317,318,319,320,321,322,323,324,325,159],[]⟩
  | 1 => ⟨172,215,258,28,[29,28],[1,2,3,4,5,6,7,8,9,10,11,12,13,14],[326,327,328,329,330,331,332,333,334,335,336,160],[]⟩
  | 2 => ⟨172,215,258,28,[30,28,29],[2,3,4,5,6,7,8,9,10,11,12,13,14],[337,338,339,340,341,342,343,344,345,346,347,161],[]⟩
  | 3 => ⟨172,215,258,28,[31,28,29,30],[3,4,5,6,7,8,9,10,11,12,13,14],[348,349,350,351,352,353,354,355,356,357,358,162],[]⟩
  | 4 => ⟨172,215,258,28,[32,28,29,30,31],[4,5,6,7,8,9,10,11,12,13,14],[359,360,361,362,363,364,365,366,367,368,369,370],[]⟩
  | 5 => ⟨172,215,258,28,[33,28,29,30,31,32],[5,6,7,8,9,10,11,12,13,14],[371,372,373,374,375,376,377,378,379,380,381,382],[]⟩
  | 6 => ⟨172,215,258,28,[35,28,29,30,31,32,33],[7,8,9,10,11,12,13,14],[383,384,385,386,387,388,389,390,391,392,393,394,130],[]⟩
  | 7 => ⟨129,172,258,28,[37,34,35,36],[9,10,11,12,13,14],[562,563,564,565,566,567,568,569,570,571],[36,28,29,30,31,32,33,35]⟩
  | 8 => ⟨129,172,258,28,[38,34,35,36,37],[10,11,12,13,14],[572,573,574,575,576,577,578,579,580,581],[37,28,29,30,31,32,33,35]⟩
  | 9 => ⟨129,172,258,28,[39,34,35,36,37,38],[11,12,13,14],[582,583,584,585,586,587,588,589,590,591],[38,28,29,30,31,32,33,35]⟩
  | 10 => ⟨129,172,258,28,[40,34,35,36,37,38,39],[12,13,14],[592,593,594,595,596,597,598,599,600,601],[39,28,29,30,31,32,33,35]⟩
  | 11 => ⟨129,172,258,28,[42,34,35,36,37,38,39,40],[14],[602,603,604,605,606,607,608,609,610,611,612],[40,28,29,30,31,32,33,35]⟩
  | 12 => ⟨129,172,258,28,[36,34,35],[8,9,10,11,12,13,14],[642,643,644,645,646,647,648,649,650,651,652],[34,28,29,30,31,32,33]⟩
  | 13 => ⟨129,172,258,28,[34],[6,7,8,9,10,11,12,13,14],[653,654,655,656,657,658,659,660,661,662,663,664,665,666,667,668,669,670],[]⟩
  | 14 => ⟨129,172,258,28,[35,34],[7,8,9,10,11,12,13,14],[671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def bank6ReceiptOrder (i : Fin 15) : List ℕ :=
  match i.val with
  | 0 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 1 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 2 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 3 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 4 => [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11]
  | 5 => [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11]
  | 6 => [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,11,27]
  | 7 => [18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
  | 8 => [18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
  | 9 => [18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
  | 10 => [18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
  | 11 => [19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 12 => [18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
  | 13 => [18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
  | 14 => [18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
  | _ => default


def ownMiddle6 : Fin 43 ↪ Fin 689 := lab roster 6

theorem ownMiddle6_val (i : Fin 43) : (ownMiddle6 i).val=258+i.val := rfl

set_option maxHeartbeats 1500000 in
theorem unit6OK (i : Fin 30) : UnitListOK 689 258 43 28 (unit6MiddleLabels i) := by
  fin_cases i <;> constructor <;> decide +kernel

def midUnit6 : UnitBlock (I:=Fin 30) (b:=71) ownMiddle6 :=
  listedUnitBlock ownMiddle6 ownMiddle6_val unit6MiddleLabels unit6OK

def bank6Donor (i : Fin 15) : Fin 16 :=
  (#[4,4,4,4,4,4,4,3,3,3,3,3,3,3,3] : Array (Fin 16))[i.val]!

abbrev bank6Owner (i : Fin 15) := mass (bank6Donor i)
abbrev bank6Succ (i : Fin 15) := mass (next (bank6Donor i))
abbrev bank6Free (i : Fin 15) := bank6Owner i - (71-bank6Succ i)

set_option maxHeartbeats 2000000 in
theorem bank6OK (i : Fin 15) : BankOK 689 71 (bank6Owner i) (bank6Succ i) 43
    (bank6Free i) (bank6 i) := by
  fin_cases i <;> constructor <;> decide +kernel

theorem bank6ReceiptSize (i : Fin 15) : (bank6ReceiptOrder i).length=28 := by
  fin_cases i <;> decide +kernel

theorem bank6ReceiptNodup (i : Fin 15) : (bank6ReceiptOrder i).Nodup := by
  fin_cases i <;> decide +kernel

theorem bank6ReceiptBound (i : Fin 15) :
    (bank6ReceiptOrder i).all (fun j => j<28)=true := by
  fin_cases i <;> decide +kernel

def bank6Order (i : Fin 15) : BankIndex (bank6 i) ≃ Fin 28 :=
  (bankEquiv (bank6OK i)).trans (receiptOrderEquiv (bank6ReceiptOrder i)
    (bank6ReceiptSize i) (bank6ReceiptNodup i) (bank6ReceiptBound i))

abbrev bank6S (i : Fin 15) := midFramesFor188 6 (next (bank6Donor i))

def bank6E (i : Fin 15) :
    Fin (71-bank6Succ i) ⊕ Fin (bank6Free i) ≃ Fin (bank6Owner i) :=
  finSumFinEquiv.trans (finCongr (bank6OK i).width)

theorem bank6Disj (i : Fin 15) :
    ∀ j k, outPart (bank6S i) j ≠ outPart (midFramesFor188 6 6) k :=
  midFramesFor188_disjoint 6 (next (bank6Donor i)) (by fin_cases i <;> decide +kernel)

theorem bank6_owner (i : Fin 15) :
    (frozenLabels (bank6OK i)).receiver=ownMiddle6 := by
  fin_cases i <;> rfl

theorem bank6_donor (i : Fin 15) :
    (frozenLabels (bank6OK i)).donor=lab roster (bank6Donor i) := by
  fin_cases i <;> rfl

theorem bank6_successor (i : Fin 15) :
    (frozenLabels (bank6OK i)).successor=lab roster (next (bank6Donor i)) := by
  fin_cases i <;> rfl

theorem bank6_core (i : Fin 15) :
    (bank6 i).cutoff=coreWidth (bank6Donor i) := by
  fin_cases i <;> rfl

abbrev middleD6 : Fin 43 ⊕ Fin 28 ≃ Fin 71 := midFramesFor188 6 6

def middleMatrix6 (i : Fin 45) :
    Matrix (Fin 28) (Fin 28) (MvPolynomial (RawVar 689 71) ℂ) :=
  Sum.elim (unitPoly midUnit6 middleD6)
    (fun j => bankMatrix (bank6OK j) (bank6S j) middleD6 (bank6E j)
      (bank6Order j)) (decodeMiddle6 i)

theorem middle6_local (i : Fin 45) :
    ∃ p : RawVar 689 71→ℂ, Function.Surjective
      (((middleMatrix6 i).map (eval p)).mulVec) := by
  cases h : decodeMiddle6 i with
  | inl j =>
    simpa only [middleMatrix6,h,Sum.elim_inl] using unitPoly_local midUnit6 middleD6 j
  | inr j =>
    obtain ⟨p,hp⟩ := bank_matrix_local (bank6OK j) (bank6S j) middleD6
      (bank6E j) (bank6Order j) (bank6Disj j)
    refine ⟨p,?_⟩
    rw [middleMatrix6,h,Sum.elim_inr, hp]
    exact fun v => ⟨v,Matrix.one_mulVec v⟩

def middleRows6 (x : RawVar 689 71 → ℂ) (s : Fin 45) (j : Fin 28) : Coords 71 :=
  Sum.elim (fun i => middleRaw x (midUnit6.labels i j))
    (fun i k => eval x (nestedRow (frozenLabels (bank6OK i))
      (bank6S i) (bank6E i)
      (unitsEmb (bank6OK i)) (survivorsEmb (bank6OK i)) (bank6 i).cutoff
      ((bank6Order i).symm j) k)) (decodeMiddle6 s)

theorem middleRows6_project (x : RawVar 689 71 → ℂ) (s : Fin 45) (j : Fin 28) :
    vecMul (middleRows6 x s j) (middleChart roster (midFramesFor188 6) x 6) =
      ((middleMatrix6 s).map (eval x)).col j := by
  rw [middleChart,middlePoly]
  cases hi : decodeMiddle6 s with
  | inl i =>
    simp only [middleRows6,middleMatrix6,hi,Sum.elim_inl]
    exact (unitPoly_col midUnit6 middleD6 i x j).symm
  | inr i =>
    simp only [middleRows6,middleMatrix6,hi,Sum.elim_inr]
    have hh := bank_column_readback (bank6OK i) (bank6S i) middleD6
      (bank6E i) (bank6Order i) x j
    dsimp only at hh
    rw [bank6_owner] at hh
    have hm : (markRows (b:=71) ownMiddle6).map (eval x) =
        labels (middleRaw x) ownMiddle6 := by
      funext i k
      change eval x (rawPoly (ownMiddle6 i) k) = x (ownMiddle6 i,k)
      simp only [rawPoly,eval_X]
    change vecMul _ ((polyHead (s:=43) (b:=71) middleD6 (markRows ownMiddle6)).map (eval x)) = _
    rw [eval_polyHead,hm]
    exact hh

#print axioms middle6_local
#print axioms middleRows6_project
end
end RectangularH3.SmallWide.Paired186.Ordinary
