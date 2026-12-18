import SplitGenericThirdRuns168

namespace RectangularH3.SmallWide.Split168
open RectangularH3.Packet
open RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split163 RectangularH3.SmallWide.Split165
open Matrix
noncomputable section

/-- The 28 genuine unit-only receiver-1 tickets, with their receipt
order (completion marks, then eval followed by its pure derivatives). -/
def r1CompactRuns : Fin 28 → List ThirdRun
| 0 => [⟨79,12,true⟩,⟨553,14,false⟩]
| 1 => [⟨91,12,true⟩,⟨554,14,false⟩]
| 2 => [⟨103,12,true⟩,⟨555,14,false⟩]
| 3 => [⟨115,12,true⟩,⟨556,14,false⟩]
| 4 => [⟨127,12,true⟩,⟨557,14,false⟩]
| 5 => [⟨139,12,true⟩,⟨558,14,false⟩]
| 6 => [⟨238,17,true⟩,⟨577,8,false⟩,⟨533,1,false⟩]
| 7 => [⟨255,4,true⟩,⟨578,8,false⟩,⟨588,14,false⟩]
| 8 => [⟨259,4,true⟩,⟨559,7,false⟩,⟨515,1,false⟩,⟨589,14,false⟩]
| 9 => [⟨263,4,true⟩,⟨560,7,false⟩,⟨516,1,false⟩,⟨590,14,false⟩]
| 10 => [⟨267,4,true⟩,⟨561,7,false⟩,⟨517,1,false⟩,⟨591,14,false⟩]
| 11 => [⟨271,4,true⟩,⟨562,7,false⟩,⟨518,1,false⟩,⟨592,14,false⟩]
| 12 => [⟨275,18,true⟩,⟨563,7,false⟩,⟨519,1,false⟩]
| 13 => [⟨293,18,true⟩,⟨564,7,false⟩,⟨520,1,false⟩]
| 14 => [⟨311,18,true⟩,⟨565,7,false⟩,⟨528,1,false⟩]
| 15 => [⟨329,18,true⟩,⟨566,7,false⟩,⟨529,1,false⟩]
| 16 => [⟨347,18,true⟩,⟨573,7,false⟩,⟨530,1,false⟩]
| 17 => [⟨365,18,true⟩,⟨574,7,false⟩,⟨531,1,false⟩]
| 18 => [⟨383,18,true⟩,⟨575,7,false⟩,⟨532,1,false⟩]
| 19 => [⟨469,5,true⟩,⟨521,7,false⟩,⟨583,14,false⟩]
| 20 => [⟨474,5,true⟩,⟨522,7,false⟩,⟨584,14,false⟩]
| 21 => [⟨479,5,true⟩,⟨523,7,false⟩,⟨585,14,false⟩]
| 22 => [⟨484,5,true⟩,⟨524,7,false⟩,⟨586,14,false⟩]
| 23 => [⟨489,5,true⟩,⟨525,7,false⟩,⟨587,14,false⟩]
| 24 => [⟨494,6,true⟩,⟨526,6,false⟩,⟨581,14,false⟩]
| 25 => [⟨500,6,true⟩,⟨527,6,false⟩,⟨582,14,false⟩]
| 26 => [⟨506,7,true⟩,⟨538,4,true⟩,⟨513,1,false⟩,⟨579,14,false⟩]
| 27 => [⟨542,11,true⟩,⟨514,1,false⟩,⟨580,14,false⟩]
| _ => []

def r1CompactSlots : Fin 28 → Fin 39 := ![0,1,2,3,4,5,13,14,15,16,17,18,19,20,21,22,23,24,25,30,31,32,33,34,35,36,37,38]

def r1CompactThird : ThirdSeatRuns (1:Fin 15) 28 26 := ⟨r1CompactSlots,r1CompactRuns⟩

set_option maxHeartbeats 1000000 in
theorem r1_third_check (s : Fin 28) : r1CompactThird.check s=true := by
  fin_cases s <;> decide +kernel

def unit1Third (s : Fin 28) (j : Fin 26) : Fin 593 :=
  r1CompactThird.mark r1_third_check s j

theorem unit1Third_facts (s : Fin 28) (j : Fin 26) :
    outsideNumber 1 (unit1Third s j).val ∧
      thirdAssigned 1 (unit1Third s j)=r1CompactSlots s :=
  r1CompactThird.mark_facts r1_third_check s j

theorem unit1_third_of_full
    (z : ListOf 593 118) (G : Matrix (Fin 118) (Fin 39) ℂ)
    (hfull : ∀ t : Exterior roster next 1,vecMul (z t.val) G=axis (thirdAssigned 1 t.val))
    (s : Fin 28) (j : Fin 26) : vecMul (z (unit1Third s j)) G=axis (r1CompactSlots s) :=
  r1CompactThird.factor_of_full r1_third_check z G hfull s j

#print axioms r1_third_check
#print axioms unit1Third_facts
#print axioms unit1_third_of_full
end
end RectangularH3.SmallWide.Split168
