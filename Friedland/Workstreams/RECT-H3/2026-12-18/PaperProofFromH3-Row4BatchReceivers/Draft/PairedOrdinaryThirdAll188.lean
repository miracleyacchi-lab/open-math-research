import PairedThirdBridge188
import PairedOrdinaryThird0187
import PairedOrdinaryThird1187
import PairedOrdinaryThird2187
import PairedOrdinaryThird3187
import PairedOrdinaryThird4187
import PairedOrdinaryThird5187
import PairedOrdinaryThird6187
import PairedOrdinaryThird7187
import PairedOrdinaryThird8187
import PairedOrdinaryThird9187
import PairedOrdinaryThird10187
import PairedOrdinaryThird11187
import PairedOrdinaryThird12187
import PairedOrdinaryThird13187
import PairedOrdinaryThird14187
import PairedOrdinaryThird15187

namespace RectangularH3.SmallWide.Paired187.Ordinary

open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired186.Ordinary

noncomputable section

private theorem thirdSumLe (g : Fin 16) : thirdDim mass next g ≤ 131 := by
  fin_cases g <;> decide +kernel

theorem ordinaryThirdPos (g : Fin 16) : 0 < 131 - thirdDim mass next g := by
  fin_cases g <;> decide +kernel

def ordinaryThirdFrame (g : Fin 16) :
    Fin (thirdDim mass next g) ⊕ Fin (131 - thirdDim mass next g) ≃ Fin 131 :=
  finSumFinEquiv.trans (finCongr (by have h := thirdSumLe g; omega))

/-- Each chart uses exactly the already-verified receipt for that receiver. -/
def ordinaryThirdReceipt : (g : Fin 16) → ThirdReceipt 131 mass next g :=
  @Fin.cases 15 (fun g => ThirdReceipt 131 mass next g) data0 (
    @Fin.cases 14 (fun g => ThirdReceipt 131 mass next g.succ) data1 (
      @Fin.cases 13 (fun g => ThirdReceipt 131 mass next g.succ.succ) data2 (
        @Fin.cases 12 (fun g => ThirdReceipt 131 mass next g.succ.succ.succ) data3 (
        @Fin.cases 11 (fun g => ThirdReceipt 131 mass next g.succ.succ.succ.succ) data4 (
        @Fin.cases 10 (fun g => ThirdReceipt 131 mass next g.succ.succ.succ.succ.succ) data5 (
        @Fin.cases 9 (fun g => ThirdReceipt 131 mass next g.succ.succ.succ.succ.succ.succ) data6 (
        @Fin.cases 8 (fun g => ThirdReceipt 131 mass next g.succ.succ.succ.succ.succ.succ.succ) data7 (
        @Fin.cases 7 (fun g => ThirdReceipt 131 mass next g.succ.succ.succ.succ.succ.succ.succ.succ) data8 (
        @Fin.cases 6 (fun g => ThirdReceipt 131 mass next g.succ.succ.succ.succ.succ.succ.succ.succ.succ) data9 (
        @Fin.cases 5 (fun g => ThirdReceipt 131 mass next g.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ) data10 (
        @Fin.cases 4 (fun g => ThirdReceipt 131 mass next g.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ) data11 (
        @Fin.cases 3 (fun g => ThirdReceipt 131 mass next g.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ) data12 (
        @Fin.cases 2 (fun g => ThirdReceipt 131 mass next g.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ) data13 (
        @Fin.cases 1 (fun g => ThirdReceipt 131 mass next g.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ) data14 (
        @Fin.cases 0 (fun g => ThirdReceipt 131 mass next g.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ) data15 (
        fun g => Fin.elim0 g))))))))))))))))

/-- All spot counts and mark checks remain integer-only and in archive order. -/
theorem ordinaryThirdChecks (g : Fin 16) :
    ∀ i, (ordinaryThirdReceipt g).check start 689 (71 - mass g) i := by
  fin_cases g <;> first | exact checks0 | exact checks1 | exact checks2 | exact checks3 | exact checks4 | exact checks5 | exact checks6 | exact checks7 | exact checks8 | exact checks9 | exact checks10 | exact checks11 | exact checks12 | exact checks13 | exact checks14 | exact checks15

def ordinaryThirdMark (g : Fin 16) :
    Fin (131 - thirdDim mass next g) → Fin (71 - mass g) → Fin 689 :=
  (ordinaryThirdReceipt g).mark (ordinaryThirdChecks g)

theorem ordinaryThirdMarkReadback (g : Fin 16)
    (i : Fin (131 - thirdDim mass next g)) (j : Fin (71 - mass g)) :
    (ordinaryThirdMark g i j).val = ((ordinaryThirdReceipt g).labels i)[j.val]! :=
  (ordinaryThirdReceipt g).mark_readback (ordinaryThirdChecks g) i j

def ordinaryThirdSlot (g : Fin 16) :
    Fin 689 → Fin (131 - thirdDim mass next g) :=
  (ordinaryThirdReceipt g).slot (ordinaryThirdPos g)

theorem ordinaryThirdFits (g : Fin 16)
    (i : Fin (131 - thirdDim mass next g)) (j : Fin (71 - mass g)) :
    ordinaryThirdSlot g (ordinaryThirdMark g i j) = i :=
  (ordinaryThirdReceipt g).mark_fits (ordinaryThirdChecks g) (ordinaryThirdPos g) i j

theorem ordinaryThirdExterior (g : Fin 16)
    (i : Fin (131 - thirdDim mass next g)) (j : Fin (71 - mass g)) :
    (roster.symm (ordinaryThirdMark g i j)).1 ≠ g ∧
    (roster.symm (ordinaryThirdMark g i j)).1 ≠ next.symm g :=
  (ordinaryThirdReceipt g).mark_exterior (ordinaryThirdChecks g) roster
    (by intro u v; rfl) i j

theorem ordinaryThirdSpecializes (g : Fin 16) :
    ∃ q : RawVar 689 131 → ℂ,
      (pivotBlock (ordinaryThirdFrame g)
        ((markRows (b:=131) (thirdHead roster next noFixed g)).map (eval q))).det = 1 ∧
      ∀ i j, vecMul (fun l => q (ordinaryThirdMark g i j,l))
        ((polyHead (ordinaryThirdFrame g)
          (markRows (thirdHead roster next noFixed g))).map (eval q)) = axis i :=
  (ordinaryThirdReceipt g).specialize (ordinaryThirdChecks g) roster
    (by intro u v; rfl) noFixed (ordinaryThirdFrame g) (ordinaryThirdPos g)

#print axioms ordinaryThirdChecks
#print axioms ordinaryThirdFits
#print axioms ordinaryThirdExterior
#print axioms ordinaryThirdSpecializes
end
end RectangularH3.SmallWide.Paired187.Ordinary
