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

def midUnitSlots2 (i : Fin 30) : Fin 45 := (#[0,1,2,3,4,5,6,7,8,9,10,11,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,41,42] : Array (Fin 45))[i.val]!
def bankSlots2 (i : Fin 15) : Fin 45 := (#[12,13,14,15,16,33,34,35,36,37,38,39,40,43,44] : Array (Fin 45))[i.val]!
def decodeMiddle2 (i : Fin 45) : Fin 30 ⊕ Fin 15 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inl 12,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inr 5,.inr 6,.inr 7,.inr 8,.inr 9,.inr 10,.inr 11,.inr 12,.inl 28,.inl 29,.inr 13,.inr 14] : Array (Fin 30 ⊕ Fin 15))[i.val]!

theorem middle2_slot_readback (i : Fin 45) :
    Sum.elim midUnitSlots2 bankSlots2 (decodeMiddle2 i)=i := by
  fin_cases i <;> decide +kernel

def unit2MiddleLabels (i : Fin 30) : List ℕ :=
  match i.val with
  | 0 => [129,130,131,132,133,134,135,136,137,138,139,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,647]
  | 1 => [140,141,142,143,144,145,146,147,148,149,150,1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15,648]
  | 2 => [151,152,153,154,155,156,157,158,159,160,161,2,0,1,3,4,5,6,7,8,9,10,11,12,13,14,15,649]
  | 3 => [162,163,164,165,166,167,168,169,170,171,172,3,0,1,2,4,5,6,7,8,9,10,11,12,13,14,15,650]
  | 4 => [173,174,175,176,177,178,179,180,181,182,183,4,0,1,2,3,5,6,7,8,9,10,11,12,13,14,15,651]
  | 5 => [184,185,186,187,188,189,190,191,192,193,194,5,0,1,2,3,4,6,7,8,9,10,11,12,13,14,15,652]
  | 6 => [195,196,197,198,199,200,201,202,203,204,205,6,0,1,2,3,4,5,7,8,9,10,11,12,13,14,15,653]
  | 7 => [206,207,208,209,210,211,212,213,214,215,216,7,0,1,2,3,4,5,6,8,9,10,11,12,13,14,15,654]
  | 8 => [217,218,219,220,221,222,223,224,225,226,227,8,0,1,2,3,4,5,6,7,9,10,11,12,13,14,15,655]
  | 9 => [228,229,230,231,232,233,234,235,236,237,238,9,0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,656]
  | 10 => [239,240,241,242,243,244,245,246,247,248,249,10,0,1,2,3,4,5,6,7,8,9,11,12,13,14,15,673]
  | 11 => [250,251,252,253,254,255,256,257,258,259,260,11,0,1,2,3,4,5,6,7,8,9,10,12,13,14,15,674]
  | 12 => [317,318,319,320,321,322,323,324,325,326,12,0,1,2,3,4,5,6,7,8,9,10,11,659,657,658,660,661]
  | 13 => [327,328,329,330,331,332,333,334,335,336,13,0,1,2,3,4,5,6,7,8,9,10,11,660,657,658,659,661]
  | 14 => [337,338,339,340,341,342,343,344,345,346,14,0,1,2,3,4,5,6,7,8,9,10,11,661,657,658,659,660]
  | 15 => [347,348,349,350,351,352,353,354,355,356,15,0,1,2,3,4,5,6,7,8,9,10,11,662,657,658,659,660]
  | 16 => [357,358,359,360,361,362,363,364,365,366,16,0,1,2,3,4,5,6,7,8,9,10,11,663,657,658,659,660]
  | 17 => [367,368,369,370,371,372,373,374,375,376,17,0,1,2,3,4,5,6,7,8,9,10,11,664,657,658,659,660]
  | 18 => [377,378,379,380,381,382,383,384,385,386,18,0,1,2,3,4,5,6,7,8,9,10,11,665,657,658,659,660]
  | 19 => [387,388,389,390,391,392,393,394,395,396,19,0,1,2,3,4,5,6,7,8,9,10,11,666,657,658,659,660]
  | 20 => [397,398,399,400,401,402,403,404,405,406,20,0,1,2,3,4,5,6,7,8,9,10,11,667,657,658,659,660]
  | 21 => [407,408,409,410,411,412,413,414,415,416,21,0,1,2,3,4,5,6,7,8,9,10,11,668,657,658,659,660]
  | 22 => [417,418,419,420,421,422,423,424,425,426,22,0,1,2,3,4,5,6,7,8,9,10,11,669,657,658,659,660]
  | 23 => [427,428,429,430,431,432,433,434,435,436,23,0,1,2,3,4,5,6,7,8,9,10,11,670,657,658,659,660]
  | 24 => [437,438,439,440,441,442,443,444,445,446,24,0,1,2,3,4,5,6,7,8,9,10,11,671,657,658,659,660]
  | 25 => [447,448,449,450,451,452,453,454,455,456,25,0,1,2,3,4,5,6,7,8,9,10,11,672,657,658,659,660]
  | 26 => [457,458,459,460,461,462,463,464,465,466,467,468,469,470,26,0,1,2,3,4,5,6,7,8,9,10,11,645]
  | 27 => [471,472,473,474,475,476,477,478,479,480,481,482,483,484,27,0,1,2,3,4,5,6,7,8,9,10,11,646]
  | 28 => [583,584,585,586,587,588,589,590,591,592,593,594,595,39,28,29,30,31,32,688,679,680,681,682,683,684,686,687]
  | 29 => [596,597,598,599,600,601,602,603,604,605,606,607,608,609,610,40,28,29,30,31,32,685,679,680,681,682,683,684]
  | _ => default

def bank2 (i : Fin 15) : BankSpec :=
  match i.val with
  | 0 => ⟨0,43,86,28,[28],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14],[261,262,263,264,265,266,267,268,269,270,271,675],[]⟩
  | 1 => ⟨0,43,86,28,[29,28],[1,2,3,4,5,6,7,8,9,10,11,12,13,14],[272,273,274,275,276,277,278,279,280,281,282,676],[]⟩
  | 2 => ⟨0,43,86,28,[30,28,29],[2,3,4,5,6,7,8,9,10,11,12,13,14],[283,284,285,286,287,288,289,290,291,292,293,677],[]⟩
  | 3 => ⟨0,43,86,28,[31,28,29,30],[3,4,5,6,7,8,9,10,11,12,13,14],[294,295,296,297,298,299,300,301,302,303,304,678],[]⟩
  | 4 => ⟨0,43,86,28,[32,28,29,30,31],[4,5,6,7,8,9,10,11,12,13,14],[305,306,307,308,309,310,311,312,313,314,315,316],[]⟩
  | 5 => ⟨0,43,86,28,[41,28,29,30,31,32],[13,14],[485,486,487,488,489,490,491,492,493,494,495,496,497,498,499,657,658,659,660,661],[]⟩
  | 6 => ⟨0,43,86,28,[42,28,29,30,31,32,41],[14],[500,501,502,503,504,505,506,507,508,509,510,511,512,513,514,658,657,659,660,661],[]⟩
  | 7 => ⟨645,0,86,28,[36,34,35],[8,9,10,11,12,13,14,15],[515,516,517,518,519,520,521,522,523,524,525],[33,28,29,30,31,32]⟩
  | 8 => ⟨645,0,86,28,[37,34,35,36],[9,10,11,12,13,14,15],[526,527,528,529,530,531,532,533,534,535,536],[34,28,29,30,31,32]⟩
  | 9 => ⟨645,0,86,28,[38,34,35,36,37],[10,11,12,13,14,15],[537,538,539,540,541,542,543,544,545,546,547],[35,28,29,30,31,32]⟩
  | 10 => ⟨645,0,86,28,[39,34,35,36,37,38],[11,12,13,14,15],[548,549,550,551,552,553,554,555,556,557,558],[36,28,29,30,31,32]⟩
  | 11 => ⟨645,0,86,28,[41,34,35,36,37,38,39],[13,14,15],[559,560,561,562,563,564,565,566,567,568,569,570],[37,28,29,30,31,32]⟩
  | 12 => ⟨645,0,86,28,[42,34,35,36,37,38,39,41],[14,15],[571,572,573,574,575,576,577,578,579,580,581,582],[38,28,29,30,31,32]⟩
  | 13 => ⟨645,0,86,28,[34],[6,7,8,9,10,11,12,13,14,15],[611,612,613,614,615,616,617,618,619,620,621,622,623,624,625,626,627],[]⟩
  | 14 => ⟨645,0,86,28,[35,34],[7,8,9,10,11,12,13,14,15],[628,629,630,631,632,633,634,635,636,637,638,639,640,641,642,643,644],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def bank2ReceiptOrder (i : Fin 15) : List ℕ :=
  match i.val with
  | 0 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 1 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 2 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 3 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 4 => [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11]
  | 5 => [15,16,17,18,19,20,21,22,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,23,24,25,26,27]
  | 6 => [15,16,17,18,19,20,21,22,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,23,24,25,26,27]
  | 7 => [17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  | 8 => [17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  | 9 => [17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  | 10 => [17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  | 11 => [18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
  | 12 => [18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
  | 13 => [17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  | 14 => [17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  | _ => default


def ownMiddle2 : Fin 43 ↪ Fin 689 := lab roster 2

theorem ownMiddle2_val (i : Fin 43) : (ownMiddle2 i).val=86+i.val := rfl

set_option maxHeartbeats 1500000 in
theorem unit2OK (i : Fin 30) : UnitListOK 689 86 43 28 (unit2MiddleLabels i) := by
  fin_cases i <;> constructor <;> decide +kernel

def midUnit2 : UnitBlock (I:=Fin 30) (b:=71) ownMiddle2 :=
  listedUnitBlock ownMiddle2 ownMiddle2_val unit2MiddleLabels unit2OK

def bank2Donor (i : Fin 15) : Fin 16 :=
  (#[0,0,0,0,0,0,0,15,15,15,15,15,15,15,15] : Array (Fin 16))[i.val]!

abbrev bank2Owner (i : Fin 15) := mass (bank2Donor i)
abbrev bank2Succ (i : Fin 15) := mass (next (bank2Donor i))
abbrev bank2Free (i : Fin 15) := bank2Owner i - (71-bank2Succ i)

set_option maxHeartbeats 2000000 in
theorem bank2OK (i : Fin 15) : BankOK 689 71 (bank2Owner i) (bank2Succ i) 43
    (bank2Free i) (bank2 i) := by
  fin_cases i <;> constructor <;> decide +kernel

theorem bank2ReceiptSize (i : Fin 15) : (bank2ReceiptOrder i).length=28 := by
  fin_cases i <;> decide +kernel

theorem bank2ReceiptNodup (i : Fin 15) : (bank2ReceiptOrder i).Nodup := by
  fin_cases i <;> decide +kernel

theorem bank2ReceiptBound (i : Fin 15) :
    (bank2ReceiptOrder i).all (fun j => j<28)=true := by
  fin_cases i <;> decide +kernel

def bank2Order (i : Fin 15) : BankIndex (bank2 i) ≃ Fin 28 :=
  (bankEquiv (bank2OK i)).trans (receiptOrderEquiv (bank2ReceiptOrder i)
    (bank2ReceiptSize i) (bank2ReceiptNodup i) (bank2ReceiptBound i))

abbrev bank2S (i : Fin 15) := midFramesFor188 2 (next (bank2Donor i))

def bank2E (i : Fin 15) :
    Fin (71-bank2Succ i) ⊕ Fin (bank2Free i) ≃ Fin (bank2Owner i) :=
  finSumFinEquiv.trans (finCongr (bank2OK i).width)

theorem bank2Disj (i : Fin 15) :
    ∀ j k, outPart (bank2S i) j ≠ outPart (midFramesFor188 2 2) k :=
  midFramesFor188_disjoint 2 (next (bank2Donor i)) (by fin_cases i <;> decide +kernel)

theorem bank2_owner (i : Fin 15) :
    (frozenLabels (bank2OK i)).receiver=ownMiddle2 := by
  fin_cases i <;> rfl

theorem bank2_donor (i : Fin 15) :
    (frozenLabels (bank2OK i)).donor=lab roster (bank2Donor i) := by
  fin_cases i <;> rfl

theorem bank2_successor (i : Fin 15) :
    (frozenLabels (bank2OK i)).successor=lab roster (next (bank2Donor i)) := by
  fin_cases i <;> rfl

theorem bank2_core (i : Fin 15) :
    (bank2 i).cutoff=coreWidth (bank2Donor i) := by
  fin_cases i <;> rfl

abbrev middleD2 : Fin 43 ⊕ Fin 28 ≃ Fin 71 := midFramesFor188 2 2

def middleMatrix2 (i : Fin 45) :
    Matrix (Fin 28) (Fin 28) (MvPolynomial (RawVar 689 71) ℂ) :=
  Sum.elim (unitPoly midUnit2 middleD2)
    (fun j => bankMatrix (bank2OK j) (bank2S j) middleD2 (bank2E j)
      (bank2Order j)) (decodeMiddle2 i)

theorem middle2_local (i : Fin 45) :
    ∃ p : RawVar 689 71→ℂ, Function.Surjective
      (((middleMatrix2 i).map (eval p)).mulVec) := by
  cases h : decodeMiddle2 i with
  | inl j =>
    simpa only [middleMatrix2,h,Sum.elim_inl] using unitPoly_local midUnit2 middleD2 j
  | inr j =>
    obtain ⟨p,hp⟩ := bank_matrix_local (bank2OK j) (bank2S j) middleD2
      (bank2E j) (bank2Order j) (bank2Disj j)
    refine ⟨p,?_⟩
    rw [middleMatrix2,h,Sum.elim_inr, hp]
    exact fun v => ⟨v,Matrix.one_mulVec v⟩

def middleRows2 (x : RawVar 689 71 → ℂ) (s : Fin 45) (j : Fin 28) : Coords 71 :=
  Sum.elim (fun i => middleRaw x (midUnit2.labels i j))
    (fun i k => eval x (nestedRow (frozenLabels (bank2OK i))
      (bank2S i) (bank2E i)
      (unitsEmb (bank2OK i)) (survivorsEmb (bank2OK i)) (bank2 i).cutoff
      ((bank2Order i).symm j) k)) (decodeMiddle2 s)

theorem middleRows2_project (x : RawVar 689 71 → ℂ) (s : Fin 45) (j : Fin 28) :
    vecMul (middleRows2 x s j) (middleChart roster (midFramesFor188 2) x 2) =
      ((middleMatrix2 s).map (eval x)).col j := by
  rw [middleChart,middlePoly]
  cases hi : decodeMiddle2 s with
  | inl i =>
    simp only [middleRows2,middleMatrix2,hi,Sum.elim_inl]
    exact (unitPoly_col midUnit2 middleD2 i x j).symm
  | inr i =>
    simp only [middleRows2,middleMatrix2,hi,Sum.elim_inr]
    have hh := bank_column_readback (bank2OK i) (bank2S i) middleD2
      (bank2E i) (bank2Order i) x j
    dsimp only at hh
    rw [bank2_owner] at hh
    have hm : (markRows (b:=71) ownMiddle2).map (eval x) =
        labels (middleRaw x) ownMiddle2 := by
      funext i k
      change eval x (rawPoly (ownMiddle2 i) k) = x (ownMiddle2 i,k)
      simp only [rawPoly,eval_X]
    change vecMul _ ((polyHead (s:=43) (b:=71) middleD2 (markRows ownMiddle2)).map (eval x)) = _
    rw [eval_polyHead,hm]
    exact hh

#print axioms middle2_local
#print axioms middleRows2_project
end
end RectangularH3.SmallWide.Paired186.Ordinary
