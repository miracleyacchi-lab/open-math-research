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

def midUnitSlots10 (i : Fin 30) : Fin 45 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,41,42] : Array (Fin 45))[i.val]!
def bankSlots10 (i : Fin 15) : Fin 45 := (#[28,29,30,31,32,33,34,35,36,37,38,39,40,43,44] : Array (Fin 45))[i.val]!
def decodeMiddle10 (i : Fin 45) : Fin 30 ⊕ Fin 15 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inr 9,.inr 10,.inr 11,.inr 12,.inl 28,.inl 29,.inr 13,.inr 14] : Array (Fin 30 ⊕ Fin 15))[i.val]!

theorem middle10_slot_readback (i : Fin 45) :
    Sum.elim midUnitSlots10 bankSlots10 (decodeMiddle10 i)=i := by
  fin_cases i <;> decide +kernel

def unit10MiddleLabels (i : Fin 30) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,359,317,315]
  | 1 => [10,11,12,13,14,15,16,17,18,19,345,344,346,347,348,349,350,351,352,353,354,355,356,357,358,359,318,315]
  | 2 => [20,21,22,23,24,25,26,27,28,29,346,344,345,347,348,349,350,351,352,353,354,355,356,357,358,359,319,315]
  | 3 => [30,31,32,33,34,35,36,37,38,39,347,344,345,346,348,349,350,351,352,353,354,355,356,357,358,359,320,315]
  | 4 => [40,41,42,43,44,45,46,47,48,49,348,344,345,346,347,349,350,351,352,353,354,355,356,357,358,359,321,315]
  | 5 => [50,51,52,53,54,55,56,57,58,59,349,344,345,346,347,348,350,351,352,353,354,355,356,357,358,359,322,315]
  | 6 => [60,61,62,63,64,65,66,67,68,69,350,344,345,346,347,348,349,351,352,353,354,355,356,357,358,359,323,315]
  | 7 => [70,71,72,73,74,75,76,77,78,79,351,344,345,346,347,348,349,350,352,353,354,355,356,357,358,359,324,315]
  | 8 => [80,81,82,83,84,85,86,87,88,89,352,344,345,346,347,348,349,350,351,353,354,355,356,357,358,359,325,315]
  | 9 => [90,91,92,93,94,95,96,97,98,99,353,344,345,346,347,348,349,350,351,352,354,355,356,357,358,359,326,315]
  | 10 => [100,101,102,103,104,105,106,107,108,109,354,344,345,346,347,348,349,350,351,352,353,355,356,357,358,359,327,315]
  | 11 => [110,111,112,113,114,115,116,117,118,119,355,344,345,346,347,348,349,350,351,352,353,354,356,357,358,359,328,315]
  | 12 => [120,121,122,123,124,125,126,127,128,129,130,356,344,345,346,347,348,349,350,351,352,353,354,355,357,358,359,301]
  | 13 => [131,132,133,134,135,136,137,138,139,140,141,357,344,345,346,347,348,349,350,351,352,353,354,355,356,358,359,302]
  | 14 => [142,143,144,145,146,147,148,149,150,151,152,358,344,345,346,347,348,349,350,351,352,353,354,355,356,357,359,303]
  | 15 => [153,154,155,156,157,158,159,160,161,162,163,359,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,304]
  | 16 => [164,165,166,167,168,169,170,171,172,173,174,360,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,305]
  | 17 => [175,176,177,178,179,180,181,182,183,184,185,361,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,306]
  | 18 => [186,187,188,189,190,191,192,193,194,195,196,362,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,307]
  | 19 => [197,198,199,200,201,202,203,204,205,206,207,363,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,308]
  | 20 => [208,209,210,211,212,213,214,215,216,217,218,364,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,309]
  | 21 => [219,220,221,222,223,224,225,226,227,228,229,365,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,310]
  | 22 => [230,231,232,233,234,235,236,237,238,239,240,366,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,311]
  | 23 => [241,242,243,244,245,246,247,248,249,250,251,367,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,312]
  | 24 => [252,253,254,255,256,257,258,259,260,261,262,368,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,313]
  | 25 => [263,264,265,266,267,268,269,270,271,272,273,369,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,314]
  | 26 => [274,275,276,277,278,279,280,281,282,283,284,370,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,329]
  | 27 => [285,286,287,288,289,290,291,292,293,294,295,371,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,330]
  | 28 => [619,620,621,622,623,624,625,626,627,628,629,630,631,384,372,373,374,375,376,377,378,379,342,337,338,339,340,341]
  | 29 => [632,633,634,635,636,637,638,639,640,641,642,643,644,645,646,647,648,385,372,373,374,375,376,377,378,379,315,316]
  | _ => default

def bank10 (i : Fin 15) : BankSpec :=
  match i.val with
  | 0 => ⟨344,387,430,28,[28],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14],[296,297,298,299,300,473,474,475,476,477,478,331],[]⟩
  | 1 => ⟨344,387,430,28,[29,28],[1,2,3,4,5,6,7,8,9,10,11,12,13,14],[479,480,481,482,483,484,485,486,487,488,489,332],[]⟩
  | 2 => ⟨344,387,430,28,[30,28,29],[2,3,4,5,6,7,8,9,10,11,12,13,14],[490,491,492,493,494,495,496,497,498,499,500,333],[]⟩
  | 3 => ⟨344,387,430,28,[31,28,29,30],[3,4,5,6,7,8,9,10,11,12,13,14],[501,502,503,504,505,506,507,508,509,510,511,334],[]⟩
  | 4 => ⟨344,387,430,28,[32,28,29,30,31],[4,5,6,7,8,9,10,11,12,13,14],[512,513,514,515,516,517,518,519,520,521,522,335],[]⟩
  | 5 => ⟨344,387,430,28,[33,28,29,30,31,32],[5,6,7,8,9,10,11,12,13,14],[523,524,525,526,527,528,529,530,531,532,533,336],[]⟩
  | 6 => ⟨344,387,430,28,[34,28,29,30,31,32,33],[6,7,8,9,10,11,12,13,14],[534,535,536,537,538,539,540,541,542,543,544,545],[]⟩
  | 7 => ⟨344,387,430,28,[35,28,29,30,31,32,33,34],[7,8,9,10,11,12,13,14],[546,547,548,549,550,551,552,553,554,555,556,557],[]⟩
  | 8 => ⟨344,387,430,28,[42,28,29,30,31,32,33,34,35],[14],[558,559,560,561,562,563,564,565,566,567,568,569,570,571,572,573,316,315],[]⟩
  | 9 => ⟨301,344,430,28,[38,36,37],[10,11,12,13,14],[574,575,576,577,578,579,580,581,582,583,584],[36,28,29,30,31,32,33,34,35]⟩
  | 10 => ⟨301,344,430,28,[39,36,37,38],[11,12,13,14],[585,586,587,588,589,590,591,592,593,594,595],[37,28,29,30,31,32,33,34,35]⟩
  | 11 => ⟨301,344,430,28,[40,36,37,38,39],[12,13,14],[596,597,598,599,600,601,602,603,604,605,606],[38,28,29,30,31,32,33,34,35]⟩
  | 12 => ⟨301,344,430,28,[42,36,37,38,39,40],[14],[607,608,609,610,611,612,613,614,615,616,617,618],[39,28,29,30,31,32,33,34,35]⟩
  | 13 => ⟨301,344,430,28,[36],[8,9,10,11,12,13,14],[649,650,651,652,653,654,655,656,657,658,659,660,661,662,663,664,665,666,667,668],[]⟩
  | 14 => ⟨301,344,430,28,[37,36],[9,10,11,12,13,14],[669,670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def bank10ReceiptOrder (i : Fin 15) : List ℕ :=
  match i.val with
  | 0 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 1 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 2 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 3 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 4 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 5 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,27]
  | 6 => [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11]
  | 7 => [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11]
  | 8 => [16,17,18,19,20,21,22,23,24,25,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,26,27]
  | 9 => [20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 10 => [20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 11 => [20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 12 => [21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
  | 13 => [20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 14 => [20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | _ => default


def ownMiddle10 : Fin 43 ↪ Fin 689 := lab roster 10

theorem ownMiddle10_val (i : Fin 43) : (ownMiddle10 i).val=430+i.val := rfl

set_option maxHeartbeats 1500000 in
theorem unit10OK (i : Fin 30) : UnitListOK 689 430 43 28 (unit10MiddleLabels i) := by
  fin_cases i <;> constructor <;> decide +kernel

def midUnit10 : UnitBlock (I:=Fin 30) (b:=71) ownMiddle10 :=
  listedUnitBlock ownMiddle10 ownMiddle10_val unit10MiddleLabels unit10OK

def bank10Donor (i : Fin 15) : Fin 16 :=
  (#[8,8,8,8,8,8,8,8,8,7,7,7,7,7,7] : Array (Fin 16))[i.val]!

abbrev bank10Owner (i : Fin 15) := mass (bank10Donor i)
abbrev bank10Succ (i : Fin 15) := mass (next (bank10Donor i))
abbrev bank10Free (i : Fin 15) := bank10Owner i - (71-bank10Succ i)

set_option maxHeartbeats 2000000 in
theorem bank10OK (i : Fin 15) : BankOK 689 71 (bank10Owner i) (bank10Succ i) 43
    (bank10Free i) (bank10 i) := by
  fin_cases i <;> constructor <;> decide +kernel

theorem bank10ReceiptSize (i : Fin 15) : (bank10ReceiptOrder i).length=28 := by
  fin_cases i <;> decide +kernel

theorem bank10ReceiptNodup (i : Fin 15) : (bank10ReceiptOrder i).Nodup := by
  fin_cases i <;> decide +kernel

theorem bank10ReceiptBound (i : Fin 15) :
    (bank10ReceiptOrder i).all (fun j => j<28)=true := by
  fin_cases i <;> decide +kernel

def bank10Order (i : Fin 15) : BankIndex (bank10 i) ≃ Fin 28 :=
  (bankEquiv (bank10OK i)).trans (receiptOrderEquiv (bank10ReceiptOrder i)
    (bank10ReceiptSize i) (bank10ReceiptNodup i) (bank10ReceiptBound i))

abbrev bank10S (i : Fin 15) := midFramesFor188 10 (next (bank10Donor i))

def bank10E (i : Fin 15) :
    Fin (71-bank10Succ i) ⊕ Fin (bank10Free i) ≃ Fin (bank10Owner i) :=
  finSumFinEquiv.trans (finCongr (bank10OK i).width)

theorem bank10Disj (i : Fin 15) :
    ∀ j k, outPart (bank10S i) j ≠ outPart (midFramesFor188 10 10) k :=
  midFramesFor188_disjoint 10 (next (bank10Donor i)) (by fin_cases i <;> decide +kernel)

theorem bank10_owner (i : Fin 15) :
    (frozenLabels (bank10OK i)).receiver=ownMiddle10 := by
  fin_cases i <;> rfl

theorem bank10_donor (i : Fin 15) :
    (frozenLabels (bank10OK i)).donor=lab roster (bank10Donor i) := by
  fin_cases i <;> rfl

theorem bank10_successor (i : Fin 15) :
    (frozenLabels (bank10OK i)).successor=lab roster (next (bank10Donor i)) := by
  fin_cases i <;> rfl

theorem bank10_core (i : Fin 15) :
    (bank10 i).cutoff=coreWidth (bank10Donor i) := by
  fin_cases i <;> rfl

abbrev middleD10 : Fin 43 ⊕ Fin 28 ≃ Fin 71 := midFramesFor188 10 10

def middleMatrix10 (i : Fin 45) :
    Matrix (Fin 28) (Fin 28) (MvPolynomial (RawVar 689 71) ℂ) :=
  Sum.elim (unitPoly midUnit10 middleD10)
    (fun j => bankMatrix (bank10OK j) (bank10S j) middleD10 (bank10E j)
      (bank10Order j)) (decodeMiddle10 i)

theorem middle10_local (i : Fin 45) :
    ∃ p : RawVar 689 71→ℂ, Function.Surjective
      (((middleMatrix10 i).map (eval p)).mulVec) := by
  cases h : decodeMiddle10 i with
  | inl j =>
    simpa only [middleMatrix10,h,Sum.elim_inl] using unitPoly_local midUnit10 middleD10 j
  | inr j =>
    obtain ⟨p,hp⟩ := bank_matrix_local (bank10OK j) (bank10S j) middleD10
      (bank10E j) (bank10Order j) (bank10Disj j)
    refine ⟨p,?_⟩
    rw [middleMatrix10,h,Sum.elim_inr, hp]
    exact fun v => ⟨v,Matrix.one_mulVec v⟩

def middleRows10 (x : RawVar 689 71 → ℂ) (s : Fin 45) (j : Fin 28) : Coords 71 :=
  Sum.elim (fun i => middleRaw x (midUnit10.labels i j))
    (fun i k => eval x (nestedRow (frozenLabels (bank10OK i))
      (bank10S i) (bank10E i)
      (unitsEmb (bank10OK i)) (survivorsEmb (bank10OK i)) (bank10 i).cutoff
      ((bank10Order i).symm j) k)) (decodeMiddle10 s)

theorem middleRows10_project (x : RawVar 689 71 → ℂ) (s : Fin 45) (j : Fin 28) :
    vecMul (middleRows10 x s j) (middleChart roster (midFramesFor188 10) x 10) =
      ((middleMatrix10 s).map (eval x)).col j := by
  rw [middleChart,middlePoly]
  cases hi : decodeMiddle10 s with
  | inl i =>
    simp only [middleRows10,middleMatrix10,hi,Sum.elim_inl]
    exact (unitPoly_col midUnit10 middleD10 i x j).symm
  | inr i =>
    simp only [middleRows10,middleMatrix10,hi,Sum.elim_inr]
    have hh := bank_column_readback (bank10OK i) (bank10S i) middleD10
      (bank10E i) (bank10Order i) x j
    dsimp only at hh
    rw [bank10_owner] at hh
    have hm : (markRows (b:=71) ownMiddle10).map (eval x) =
        labels (middleRaw x) ownMiddle10 := by
      funext i k
      change eval x (rawPoly (ownMiddle10 i) k) = x (ownMiddle10 i,k)
      simp only [rawPoly,eval_X]
    change vecMul _ ((polyHead (s:=43) (b:=71) middleD10 (markRows ownMiddle10)).map (eval x)) = _
    rw [eval_polyHead,hm]
    exact hh

#print axioms middle10_local
#print axioms middleRows10_project
end
end RectangularH3.SmallWide.Paired186.Ordinary
