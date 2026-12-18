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

def midUnitSlots8 (i : Fin 30) : Fin 45 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,21,22,23,24,25,26,27,28,29,30,31,32,33,34,37,42] : Array (Fin 45))[i.val]!
def bankSlots8 (i : Fin 15) : Fin 45 := (#[14,15,16,17,18,19,20,35,36,38,39,40,41,43,44] : Array (Fin 45))[i.val]!
def decodeMiddle8 (i : Fin 45) : Fin 30 ⊕ Fin 15 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inr 7,.inr 8,.inl 28,.inr 9,.inr 10,.inr 11,.inr 12,.inl 29,.inr 13,.inr 14] : Array (Fin 30 ⊕ Fin 15))[i.val]!

theorem middle8_slot_readback (i : Fin 45) :
    Sum.elim midUnitSlots8 bankSlots8 (decodeMiddle8 i)=i := by
  fin_cases i <;> decide +kernel

def unit8MiddleLabels (i : Fin 30) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,216]
  | 1 => [11,12,13,14,15,16,17,18,19,20,21,259,258,260,261,262,263,264,265,266,267,268,269,270,271,272,273,217]
  | 2 => [22,23,24,25,26,27,28,29,30,31,32,260,258,259,261,262,263,264,265,266,267,268,269,270,271,272,273,218]
  | 3 => [33,34,35,36,37,38,39,40,41,42,43,261,258,259,260,262,263,264,265,266,267,268,269,270,271,272,273,219]
  | 4 => [44,45,46,47,48,49,50,51,52,53,54,262,258,259,260,261,263,264,265,266,267,268,269,270,271,272,273,220]
  | 5 => [55,56,57,58,59,60,61,62,63,64,65,263,258,259,260,261,262,264,265,266,267,268,269,270,271,272,273,221]
  | 6 => [66,67,68,69,70,71,72,73,74,75,76,264,258,259,260,261,262,263,265,266,267,268,269,270,271,272,273,222]
  | 7 => [77,78,79,80,81,82,83,84,85,86,87,265,258,259,260,261,262,263,264,266,267,268,269,270,271,272,273,223]
  | 8 => [88,89,90,91,92,93,94,95,96,97,98,266,258,259,260,261,262,263,264,265,267,268,269,270,271,272,273,224]
  | 9 => [99,100,101,102,103,104,105,106,107,108,109,267,258,259,260,261,262,263,264,265,266,268,269,270,271,272,273,225]
  | 10 => [110,111,112,113,114,115,116,117,118,119,120,268,258,259,260,261,262,263,264,265,266,267,269,270,271,272,273,226]
  | 11 => [121,122,123,124,125,126,127,128,129,130,131,269,258,259,260,261,262,263,264,265,266,267,268,270,271,272,273,227]
  | 12 => [132,133,134,135,136,137,138,139,140,141,142,270,258,259,260,261,262,263,264,265,266,267,268,269,271,272,273,243]
  | 13 => [143,144,145,146,147,148,149,150,151,152,153,271,258,259,260,261,262,263,264,265,266,267,268,269,270,272,273,244]
  | 14 => [405,406,407,408,409,410,411,412,413,414,272,258,259,260,261,262,263,264,265,266,267,268,269,270,271,230,228,229]
  | 15 => [415,416,417,418,419,420,421,422,423,424,273,258,259,260,261,262,263,264,265,266,267,268,269,270,271,231,228,229]
  | 16 => [425,426,427,428,429,430,431,432,433,434,274,258,259,260,261,262,263,264,265,266,267,268,269,270,271,232,228,229]
  | 17 => [435,436,437,438,439,440,441,442,443,444,275,258,259,260,261,262,263,264,265,266,267,268,269,270,271,233,228,229]
  | 18 => [445,446,447,448,449,450,451,452,453,454,276,258,259,260,261,262,263,264,265,266,267,268,269,270,271,234,228,229]
  | 19 => [455,456,457,458,459,460,461,462,463,464,277,258,259,260,261,262,263,264,265,266,267,268,269,270,271,235,228,229]
  | 20 => [465,466,467,468,469,470,471,472,473,474,278,258,259,260,261,262,263,264,265,266,267,268,269,270,271,236,228,229]
  | 21 => [475,476,477,478,479,480,481,482,483,484,279,258,259,260,261,262,263,264,265,266,267,268,269,270,271,237,228,229]
  | 22 => [485,486,487,488,489,490,491,492,493,494,280,258,259,260,261,262,263,264,265,266,267,268,269,270,271,238,228,229]
  | 23 => [495,496,497,498,499,500,501,502,503,504,281,258,259,260,261,262,263,264,265,266,267,268,269,270,271,239,228,229]
  | 24 => [505,506,507,508,509,510,511,512,513,514,282,258,259,260,261,262,263,264,265,266,267,268,269,270,271,240,228,229]
  | 25 => [515,516,517,518,519,520,521,522,523,524,283,258,259,260,261,262,263,264,265,266,267,268,269,270,271,241,228,229]
  | 26 => [525,526,527,528,529,530,531,532,533,534,284,258,259,260,261,262,263,264,265,266,267,268,269,270,271,242,228,229]
  | 27 => [535,536,537,538,539,540,541,542,543,544,545,546,285,258,259,260,261,262,263,264,265,266,267,268,269,270,271,215]
  | 28 => [576,577,578,579,580,581,582,583,584,585,586,587,588,589,590,299,286,287,288,289,290,291,292,298,253,250,251,252]
  | 29 => [638,639,640,641,642,643,644,645,646,647,648,649,650,297,286,287,288,289,290,291,292,257,250,251,252,254,255,256]
  | _ => default

def bank8 (i : Fin 15) : BankSpec :=
  match i.val with
  | 0 => ⟨258,301,344,28,[28],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14],[154,155,156,157,158,159,160,161,162,163,164,245],[]⟩
  | 1 => ⟨258,301,344,28,[29,28],[1,2,3,4,5,6,7,8,9,10,11,12,13,14],[165,166,167,168,169,170,171,172,173,174,175,246],[]⟩
  | 2 => ⟨258,301,344,28,[30,28,29],[2,3,4,5,6,7,8,9,10,11,12,13,14],[176,177,178,179,180,181,182,183,184,185,186,247],[]⟩
  | 3 => ⟨258,301,344,28,[31,28,29,30],[3,4,5,6,7,8,9,10,11,12,13,14],[187,188,189,190,191,192,193,194,195,196,197,248],[]⟩
  | 4 => ⟨258,301,344,28,[32,28,29,30,31],[4,5,6,7,8,9,10,11,12,13,14],[198,199,200,201,202,203,204,205,206,207,208,249],[]⟩
  | 5 => ⟨258,301,344,28,[33,28,29,30,31,32],[5,6,7,8,9,10,11,12,13,14],[209,210,211,212,213,214,387,388,389,390,391,392],[]⟩
  | 6 => ⟨258,301,344,28,[34,28,29,30,31,32,33],[6,7,8,9,10,11,12,13,14],[393,394,395,396,397,398,399,400,401,402,403,404],[]⟩
  | 7 => ⟨258,301,344,28,[40,28,29,30,31,32,33,34],[12,13,14],[547,548,549,550,551,552,553,554,555,556,557,558,559,560,229,228,230],[]⟩
  | 8 => ⟨258,301,344,28,[42,28,29,30,31,32,33,34,40],[14],[561,562,563,564,565,566,567,568,569,570,571,572,573,574,575,228,229,230],[]⟩
  | 9 => ⟨215,258,344,28,[37,35,36],[9,10,11,12,13,14],[591,592,593,594,595,596,597,598,599,600,601],[35,28,29,30,31,32,33,34]⟩
  | 10 => ⟨215,258,344,28,[39,35,36,37],[11,12,13,14],[602,603,604,605,606,607,608,609,610,611,612,613],[36,28,29,30,31,32,33,34]⟩
  | 11 => ⟨215,258,344,28,[40,35,36,37,39],[12,13,14],[614,615,616,617,618,619,620,621,622,623,624,625],[37,28,29,30,31,32,33,34]⟩
  | 12 => ⟨215,258,344,28,[41,35,36,37,39,40],[13,14],[626,627,628,629,630,631,632,633,634,635,636,637],[38,28,29,30,31,32,33,34]⟩
  | 13 => ⟨215,258,344,28,[35],[7,8,9,10,11,12,13,14],[651,652,653,654,655,656,657,658,659,660,661,662,663,664,665,666,667,668,669],[]⟩
  | 14 => ⟨215,258,344,28,[36,35],[8,9,10,11,12,13,14],[670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def bank8ReceiptOrder (i : Fin 15) : List ℕ :=
  match i.val with
  | 0 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 1 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 2 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 3 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 4 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 5 => [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11]
  | 6 => [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11]
  | 7 => [14,15,16,17,18,19,20,21,22,23,24,0,1,2,3,4,5,6,7,8,9,10,11,12,13,25,26,27]
  | 8 => [15,16,17,18,19,20,21,22,23,24,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,25,26,27]
  | 9 => [19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 10 => [20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 11 => [20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 12 => [20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 13 => [19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 14 => [19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | _ => default


def ownMiddle8 : Fin 43 ↪ Fin 689 := lab roster 8

theorem ownMiddle8_val (i : Fin 43) : (ownMiddle8 i).val=344+i.val := rfl

set_option maxHeartbeats 1500000 in
theorem unit8OK (i : Fin 30) : UnitListOK 689 344 43 28 (unit8MiddleLabels i) := by
  fin_cases i <;> constructor <;> decide +kernel

def midUnit8 : UnitBlock (I:=Fin 30) (b:=71) ownMiddle8 :=
  listedUnitBlock ownMiddle8 ownMiddle8_val unit8MiddleLabels unit8OK

def bank8Donor (i : Fin 15) : Fin 16 :=
  (#[6,6,6,6,6,6,6,6,6,5,5,5,5,5,5] : Array (Fin 16))[i.val]!

abbrev bank8Owner (i : Fin 15) := mass (bank8Donor i)
abbrev bank8Succ (i : Fin 15) := mass (next (bank8Donor i))
abbrev bank8Free (i : Fin 15) := bank8Owner i - (71-bank8Succ i)

set_option maxHeartbeats 2000000 in
theorem bank8OK (i : Fin 15) : BankOK 689 71 (bank8Owner i) (bank8Succ i) 43
    (bank8Free i) (bank8 i) := by
  fin_cases i <;> constructor <;> decide +kernel

theorem bank8ReceiptSize (i : Fin 15) : (bank8ReceiptOrder i).length=28 := by
  fin_cases i <;> decide +kernel

theorem bank8ReceiptNodup (i : Fin 15) : (bank8ReceiptOrder i).Nodup := by
  fin_cases i <;> decide +kernel

theorem bank8ReceiptBound (i : Fin 15) :
    (bank8ReceiptOrder i).all (fun j => j<28)=true := by
  fin_cases i <;> decide +kernel

def bank8Order (i : Fin 15) : BankIndex (bank8 i) ≃ Fin 28 :=
  (bankEquiv (bank8OK i)).trans (receiptOrderEquiv (bank8ReceiptOrder i)
    (bank8ReceiptSize i) (bank8ReceiptNodup i) (bank8ReceiptBound i))

abbrev bank8S (i : Fin 15) := midFramesFor188 8 (next (bank8Donor i))

def bank8E (i : Fin 15) :
    Fin (71-bank8Succ i) ⊕ Fin (bank8Free i) ≃ Fin (bank8Owner i) :=
  finSumFinEquiv.trans (finCongr (bank8OK i).width)

theorem bank8Disj (i : Fin 15) :
    ∀ j k, outPart (bank8S i) j ≠ outPart (midFramesFor188 8 8) k :=
  midFramesFor188_disjoint 8 (next (bank8Donor i)) (by fin_cases i <;> decide +kernel)

theorem bank8_owner (i : Fin 15) :
    (frozenLabels (bank8OK i)).receiver=ownMiddle8 := by
  fin_cases i <;> rfl

theorem bank8_donor (i : Fin 15) :
    (frozenLabels (bank8OK i)).donor=lab roster (bank8Donor i) := by
  fin_cases i <;> rfl

theorem bank8_successor (i : Fin 15) :
    (frozenLabels (bank8OK i)).successor=lab roster (next (bank8Donor i)) := by
  fin_cases i <;> rfl

theorem bank8_core (i : Fin 15) :
    (bank8 i).cutoff=coreWidth (bank8Donor i) := by
  fin_cases i <;> rfl

abbrev middleD8 : Fin 43 ⊕ Fin 28 ≃ Fin 71 := midFramesFor188 8 8

def middleMatrix8 (i : Fin 45) :
    Matrix (Fin 28) (Fin 28) (MvPolynomial (RawVar 689 71) ℂ) :=
  Sum.elim (unitPoly midUnit8 middleD8)
    (fun j => bankMatrix (bank8OK j) (bank8S j) middleD8 (bank8E j)
      (bank8Order j)) (decodeMiddle8 i)

theorem middle8_local (i : Fin 45) :
    ∃ p : RawVar 689 71→ℂ, Function.Surjective
      (((middleMatrix8 i).map (eval p)).mulVec) := by
  cases h : decodeMiddle8 i with
  | inl j =>
    simpa only [middleMatrix8,h,Sum.elim_inl] using unitPoly_local midUnit8 middleD8 j
  | inr j =>
    obtain ⟨p,hp⟩ := bank_matrix_local (bank8OK j) (bank8S j) middleD8
      (bank8E j) (bank8Order j) (bank8Disj j)
    refine ⟨p,?_⟩
    rw [middleMatrix8,h,Sum.elim_inr, hp]
    exact fun v => ⟨v,Matrix.one_mulVec v⟩

def middleRows8 (x : RawVar 689 71 → ℂ) (s : Fin 45) (j : Fin 28) : Coords 71 :=
  Sum.elim (fun i => middleRaw x (midUnit8.labels i j))
    (fun i k => eval x (nestedRow (frozenLabels (bank8OK i))
      (bank8S i) (bank8E i)
      (unitsEmb (bank8OK i)) (survivorsEmb (bank8OK i)) (bank8 i).cutoff
      ((bank8Order i).symm j) k)) (decodeMiddle8 s)

theorem middleRows8_project (x : RawVar 689 71 → ℂ) (s : Fin 45) (j : Fin 28) :
    vecMul (middleRows8 x s j) (middleChart roster (midFramesFor188 8) x 8) =
      ((middleMatrix8 s).map (eval x)).col j := by
  rw [middleChart,middlePoly]
  cases hi : decodeMiddle8 s with
  | inl i =>
    simp only [middleRows8,middleMatrix8,hi,Sum.elim_inl]
    exact (unitPoly_col midUnit8 middleD8 i x j).symm
  | inr i =>
    simp only [middleRows8,middleMatrix8,hi,Sum.elim_inr]
    have hh := bank_column_readback (bank8OK i) (bank8S i) middleD8
      (bank8E i) (bank8Order i) x j
    dsimp only at hh
    rw [bank8_owner] at hh
    have hm : (markRows (b:=71) ownMiddle8).map (eval x) =
        labels (middleRaw x) ownMiddle8 := by
      funext i k
      change eval x (rawPoly (ownMiddle8 i) k) = x (ownMiddle8 i,k)
      simp only [rawPoly,eval_X]
    change vecMul _ ((polyHead (s:=43) (b:=71) middleD8 (markRows ownMiddle8)).map (eval x)) = _
    rw [eval_polyHead,hm]
    exact hh

#print axioms middle8_local
#print axioms middleRows8_project
end
end RectangularH3.SmallWide.Paired186.Ordinary
