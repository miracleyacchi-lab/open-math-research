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

def midUnitSlots11 (i : Fin 30) : Fin 45 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,41,42] : Array (Fin 45))[i.val]!
def bankSlots11 (i : Fin 15) : Fin 45 := (#[28,29,30,31,32,33,34,35,36,37,38,39,40,43,44] : Array (Fin 45))[i.val]!
def decodeMiddle11 (i : Fin 45) : Fin 30 ⊕ Fin 15 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inr 9,.inr 10,.inr 11,.inr 12,.inl 28,.inl 29,.inr 13,.inr 14] : Array (Fin 30 ⊕ Fin 15))[i.val]!

theorem middle11_slot_readback (i : Fin 45) :
    Sum.elim midUnitSlots11 bankSlots11 (decodeMiddle11 i)=i := by
  fin_cases i <;> decide +kernel

def unit11MiddleLabels (i : Fin 30) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,387,388,389,390,391,392,393,394,395,396,397,398,399,400,401,402,345]
  | 1 => [11,12,13,14,15,16,17,18,19,20,21,388,387,389,390,391,392,393,394,395,396,397,398,399,400,401,402,346]
  | 2 => [22,23,24,25,26,27,28,29,30,31,32,389,387,388,390,391,392,393,394,395,396,397,398,399,400,401,402,347]
  | 3 => [33,34,35,36,37,38,39,40,41,42,43,390,387,388,389,391,392,393,394,395,396,397,398,399,400,401,402,348]
  | 4 => [44,45,46,47,48,49,50,51,52,53,54,391,387,388,389,390,392,393,394,395,396,397,398,399,400,401,402,349]
  | 5 => [55,56,57,58,59,60,61,62,63,64,65,392,387,388,389,390,391,393,394,395,396,397,398,399,400,401,402,350]
  | 6 => [66,67,68,69,70,71,72,73,74,75,76,393,387,388,389,390,391,392,394,395,396,397,398,399,400,401,402,351]
  | 7 => [77,78,79,80,81,82,83,84,85,86,87,394,387,388,389,390,391,392,393,395,396,397,398,399,400,401,402,352]
  | 8 => [88,89,90,91,92,93,94,95,96,97,98,395,387,388,389,390,391,392,393,394,396,397,398,399,400,401,402,353]
  | 9 => [99,100,101,102,103,104,105,106,107,108,109,396,387,388,389,390,391,392,393,394,395,397,398,399,400,401,402,354]
  | 10 => [110,111,112,113,114,115,116,117,118,119,120,397,387,388,389,390,391,392,393,394,395,396,398,399,400,401,402,355]
  | 11 => [121,122,123,124,125,126,127,128,129,130,131,398,387,388,389,390,391,392,393,394,395,396,397,399,400,401,402,356]
  | 12 => [132,133,134,135,136,137,138,139,140,141,142,399,387,388,389,390,391,392,393,394,395,396,397,398,400,401,402,357]
  | 13 => [143,144,145,146,147,148,149,150,151,152,153,400,387,388,389,390,391,392,393,394,395,396,397,398,399,401,402,358]
  | 14 => [154,155,156,157,158,159,160,161,162,163,164,401,387,388,389,390,391,392,393,394,395,396,397,398,399,400,402,359]
  | 15 => [165,166,167,168,169,170,171,172,173,174,175,402,387,388,389,390,391,392,393,394,395,396,397,398,399,400,401,360]
  | 16 => [176,177,178,179,180,181,182,183,184,185,186,403,387,388,389,390,391,392,393,394,395,396,397,398,399,400,401,361]
  | 17 => [187,188,189,190,191,192,193,194,195,196,197,404,387,388,389,390,391,392,393,394,395,396,397,398,399,400,401,362]
  | 18 => [198,199,200,201,202,203,204,205,206,207,208,405,387,388,389,390,391,392,393,394,395,396,397,398,399,400,401,363]
  | 19 => [209,210,211,212,213,214,215,216,217,218,219,406,387,388,389,390,391,392,393,394,395,396,397,398,399,400,401,364]
  | 20 => [220,221,222,223,224,225,226,227,228,229,230,407,387,388,389,390,391,392,393,394,395,396,397,398,399,400,401,365]
  | 21 => [231,232,233,234,235,236,237,238,239,240,241,408,387,388,389,390,391,392,393,394,395,396,397,398,399,400,401,366]
  | 22 => [242,243,244,245,246,247,248,249,250,251,252,409,387,388,389,390,391,392,393,394,395,396,397,398,399,400,401,367]
  | 23 => [253,254,255,256,257,258,259,260,261,262,263,410,387,388,389,390,391,392,393,394,395,396,397,398,399,400,401,368]
  | 24 => [264,265,266,267,268,269,270,271,272,273,274,411,387,388,389,390,391,392,393,394,395,396,397,398,399,400,401,369]
  | 25 => [275,276,277,278,279,280,281,282,283,284,285,412,387,388,389,390,391,392,393,394,395,396,397,398,399,400,401,370]
  | 26 => [286,287,288,289,290,291,292,293,294,295,296,413,387,388,389,390,391,392,393,394,395,396,397,398,399,400,401,371]
  | 27 => [297,298,299,300,301,302,303,304,305,306,307,414,387,388,389,390,391,392,393,394,395,396,397,398,399,400,401,372]
  | 28 => [621,622,623,624,625,626,627,628,629,630,631,428,415,416,417,418,419,420,421,422,423,386,380,381,382,383,384,385]
  | 29 => [632,633,634,635,636,637,638,639,640,641,642,643,644,645,646,647,648,429,415,416,417,418,419,420,421,422,423,344]
  | _ => default

def bank11 (i : Fin 15) : BankSpec :=
  match i.val with
  | 0 => ⟨387,430,473,28,[28],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14],[308,309,310,311,312,313,314,315,316,317,318,373],[]⟩
  | 1 => ⟨387,430,473,28,[29,28],[1,2,3,4,5,6,7,8,9,10,11,12,13,14],[319,320,321,322,323,324,325,326,327,328,329,374],[]⟩
  | 2 => ⟨387,430,473,28,[30,28,29],[2,3,4,5,6,7,8,9,10,11,12,13,14],[330,331,332,333,334,335,336,337,338,339,340,375],[]⟩
  | 3 => ⟨387,430,473,28,[31,28,29,30],[3,4,5,6,7,8,9,10,11,12,13,14],[341,342,343,516,517,518,519,520,521,522,523,376],[]⟩
  | 4 => ⟨387,430,473,28,[32,28,29,30,31],[4,5,6,7,8,9,10,11,12,13,14],[524,525,526,527,528,529,530,531,532,533,534,377],[]⟩
  | 5 => ⟨387,430,473,28,[33,28,29,30,31,32],[5,6,7,8,9,10,11,12,13,14],[535,536,537,538,539,540,541,542,543,544,545,378],[]⟩
  | 6 => ⟨387,430,473,28,[34,28,29,30,31,32,33],[6,7,8,9,10,11,12,13,14],[546,547,548,549,550,551,552,553,554,555,556,379],[]⟩
  | 7 => ⟨387,430,473,28,[35,28,29,30,31,32,33,34],[7,8,9,10,11,12,13,14],[557,558,559,560,561,562,563,564,565,566,567,568],[]⟩
  | 8 => ⟨387,430,473,28,[36,28,29,30,31,32,33,34,35],[8,9,10,11,12,13,14],[569,570,571,572,573,574,575,576,577,578,579,580],[]⟩
  | 9 => ⟨344,387,473,28,[38,36,37],[10,11,12,13,14],[581,582,583,584,585,586,587,588,589,590],[37,28,29,30,31,32,33,34,35,36]⟩
  | 10 => ⟨344,387,473,28,[39,36,37,38],[11,12,13,14],[591,592,593,594,595,596,597,598,599,600],[38,28,29,30,31,32,33,34,35,36]⟩
  | 11 => ⟨344,387,473,28,[40,36,37,38,39],[12,13,14],[601,602,603,604,605,606,607,608,609,610],[39,28,29,30,31,32,33,34,35,36]⟩
  | 12 => ⟨344,387,473,28,[41,36,37,38,39,40],[13,14],[611,612,613,614,615,616,617,618,619,620],[40,28,29,30,31,32,33,34,35,36]⟩
  | 13 => ⟨344,387,473,28,[36],[8,9,10,11,12,13,14],[649,650,651,652,653,654,655,656,657,658,659,660,661,662,663,664,665,666,667,668],[]⟩
  | 14 => ⟨344,387,473,28,[37,36],[9,10,11,12,13,14],[669,670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def bank11ReceiptOrder (i : Fin 15) : List ℕ :=
  match i.val with
  | 0 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 1 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 2 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 3 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 4 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 5 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 6 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 7 => [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11]
  | 8 => [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11]
  | 9 => [20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 10 => [20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 11 => [20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 12 => [20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 13 => [20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 14 => [20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | _ => default


def ownMiddle11 : Fin 43 ↪ Fin 689 := lab roster 11

theorem ownMiddle11_val (i : Fin 43) : (ownMiddle11 i).val=473+i.val := rfl

set_option maxHeartbeats 1500000 in
theorem unit11OK (i : Fin 30) : UnitListOK 689 473 43 28 (unit11MiddleLabels i) := by
  fin_cases i <;> constructor <;> decide +kernel

def midUnit11 : UnitBlock (I:=Fin 30) (b:=71) ownMiddle11 :=
  listedUnitBlock ownMiddle11 ownMiddle11_val unit11MiddleLabels unit11OK

def bank11Donor (i : Fin 15) : Fin 16 :=
  (#[9,9,9,9,9,9,9,9,9,8,8,8,8,8,8] : Array (Fin 16))[i.val]!

abbrev bank11Owner (i : Fin 15) := mass (bank11Donor i)
abbrev bank11Succ (i : Fin 15) := mass (next (bank11Donor i))
abbrev bank11Free (i : Fin 15) := bank11Owner i - (71-bank11Succ i)

set_option maxHeartbeats 2000000 in
theorem bank11OK (i : Fin 15) : BankOK 689 71 (bank11Owner i) (bank11Succ i) 43
    (bank11Free i) (bank11 i) := by
  fin_cases i <;> constructor <;> decide +kernel

theorem bank11ReceiptSize (i : Fin 15) : (bank11ReceiptOrder i).length=28 := by
  fin_cases i <;> decide +kernel

theorem bank11ReceiptNodup (i : Fin 15) : (bank11ReceiptOrder i).Nodup := by
  fin_cases i <;> decide +kernel

theorem bank11ReceiptBound (i : Fin 15) :
    (bank11ReceiptOrder i).all (fun j => j<28)=true := by
  fin_cases i <;> decide +kernel

def bank11Order (i : Fin 15) : BankIndex (bank11 i) ≃ Fin 28 :=
  (bankEquiv (bank11OK i)).trans (receiptOrderEquiv (bank11ReceiptOrder i)
    (bank11ReceiptSize i) (bank11ReceiptNodup i) (bank11ReceiptBound i))

abbrev bank11S (i : Fin 15) := midFramesFor188 11 (next (bank11Donor i))

def bank11E (i : Fin 15) :
    Fin (71-bank11Succ i) ⊕ Fin (bank11Free i) ≃ Fin (bank11Owner i) :=
  finSumFinEquiv.trans (finCongr (bank11OK i).width)

theorem bank11Disj (i : Fin 15) :
    ∀ j k, outPart (bank11S i) j ≠ outPart (midFramesFor188 11 11) k :=
  midFramesFor188_disjoint 11 (next (bank11Donor i)) (by fin_cases i <;> decide +kernel)

theorem bank11_owner (i : Fin 15) :
    (frozenLabels (bank11OK i)).receiver=ownMiddle11 := by
  fin_cases i <;> rfl

theorem bank11_donor (i : Fin 15) :
    (frozenLabels (bank11OK i)).donor=lab roster (bank11Donor i) := by
  fin_cases i <;> rfl

theorem bank11_successor (i : Fin 15) :
    (frozenLabels (bank11OK i)).successor=lab roster (next (bank11Donor i)) := by
  fin_cases i <;> rfl

theorem bank11_core (i : Fin 15) :
    (bank11 i).cutoff=coreWidth (bank11Donor i) := by
  fin_cases i <;> rfl

abbrev middleD11 : Fin 43 ⊕ Fin 28 ≃ Fin 71 := midFramesFor188 11 11

def middleMatrix11 (i : Fin 45) :
    Matrix (Fin 28) (Fin 28) (MvPolynomial (RawVar 689 71) ℂ) :=
  Sum.elim (unitPoly midUnit11 middleD11)
    (fun j => bankMatrix (bank11OK j) (bank11S j) middleD11 (bank11E j)
      (bank11Order j)) (decodeMiddle11 i)

theorem middle11_local (i : Fin 45) :
    ∃ p : RawVar 689 71→ℂ, Function.Surjective
      (((middleMatrix11 i).map (eval p)).mulVec) := by
  cases h : decodeMiddle11 i with
  | inl j =>
    simpa only [middleMatrix11,h,Sum.elim_inl] using unitPoly_local midUnit11 middleD11 j
  | inr j =>
    obtain ⟨p,hp⟩ := bank_matrix_local (bank11OK j) (bank11S j) middleD11
      (bank11E j) (bank11Order j) (bank11Disj j)
    refine ⟨p,?_⟩
    rw [middleMatrix11,h,Sum.elim_inr, hp]
    exact fun v => ⟨v,Matrix.one_mulVec v⟩

def middleRows11 (x : RawVar 689 71 → ℂ) (s : Fin 45) (j : Fin 28) : Coords 71 :=
  Sum.elim (fun i => middleRaw x (midUnit11.labels i j))
    (fun i k => eval x (nestedRow (frozenLabels (bank11OK i))
      (bank11S i) (bank11E i)
      (unitsEmb (bank11OK i)) (survivorsEmb (bank11OK i)) (bank11 i).cutoff
      ((bank11Order i).symm j) k)) (decodeMiddle11 s)

theorem middleRows11_project (x : RawVar 689 71 → ℂ) (s : Fin 45) (j : Fin 28) :
    vecMul (middleRows11 x s j) (middleChart roster (midFramesFor188 11) x 11) =
      ((middleMatrix11 s).map (eval x)).col j := by
  rw [middleChart,middlePoly]
  cases hi : decodeMiddle11 s with
  | inl i =>
    simp only [middleRows11,middleMatrix11,hi,Sum.elim_inl]
    exact (unitPoly_col midUnit11 middleD11 i x j).symm
  | inr i =>
    simp only [middleRows11,middleMatrix11,hi,Sum.elim_inr]
    have hh := bank_column_readback (bank11OK i) (bank11S i) middleD11
      (bank11E i) (bank11Order i) x j
    dsimp only at hh
    rw [bank11_owner] at hh
    have hm : (markRows (b:=71) ownMiddle11).map (eval x) =
        labels (middleRaw x) ownMiddle11 := by
      funext i k
      change eval x (rawPoly (ownMiddle11 i) k) = x (ownMiddle11 i,k)
      simp only [rawPoly,eval_X]
    change vecMul _ ((polyHead (s:=43) (b:=71) middleD11 (markRows ownMiddle11)).map (eval x)) = _
    rw [eval_polyHead,hm]
    exact hh

#print axioms middle11_local
#print axioms middleRows11_project
end
end RectangularH3.SmallWide.Paired186.Ordinary
