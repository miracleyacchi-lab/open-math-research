import R5ActualR207RadialNatChunk002039
import R5ActualR207RadialNatChunk062039
import R5ActualR207RadialNatChunk122039
import R5ActualR207RadialNatChunk182039
import R5ActualR207RadialNatChunk242039
import R5ActualR207RadialNatChunk302039
import R5ActualR207RadialNatChunk362039
import R5ActualR207RadialNatChunk422039
import R5ActualR207RadialNatChunk482039
import R5ActualR207RadialNatChunk542039
import R5ActualR207RadialNatChunk602039
import Mathlib.Tactic.FinCases
open Matrix
open RectangularH3.FBOriginalV24
namespace FACombo.R5
namespace R5ActualR2072039
noncomputable section
local instance : Fact (Nat.Prime 1000003) := ⟨prime207⟩
theorem radialRowWidth : ∀i:Fin 66,R5Packedr207_radialRREF2039.data.right[i.val]!<1000003^132 := by
  intro i
  fin_cases i
  · exact rowWidth00 0
  · exact rowWidth00 1
  · exact rowWidth00 2
  · exact rowWidth00 3
  · exact rowWidth00 4
  · exact rowWidth00 5
  · exact rowWidth06 0
  · exact rowWidth06 1
  · exact rowWidth06 2
  · exact rowWidth06 3
  · exact rowWidth06 4
  · exact rowWidth06 5
  · exact rowWidth12 0
  · exact rowWidth12 1
  · exact rowWidth12 2
  · exact rowWidth12 3
  · exact rowWidth12 4
  · exact rowWidth12 5
  · exact rowWidth18 0
  · exact rowWidth18 1
  · exact rowWidth18 2
  · exact rowWidth18 3
  · exact rowWidth18 4
  · exact rowWidth18 5
  · exact rowWidth24 0
  · exact rowWidth24 1
  · exact rowWidth24 2
  · exact rowWidth24 3
  · exact rowWidth24 4
  · exact rowWidth24 5
  · exact rowWidth30 0
  · exact rowWidth30 1
  · exact rowWidth30 2
  · exact rowWidth30 3
  · exact rowWidth30 4
  · exact rowWidth30 5
  · exact rowWidth36 0
  · exact rowWidth36 1
  · exact rowWidth36 2
  · exact rowWidth36 3
  · exact rowWidth36 4
  · exact rowWidth36 5
  · exact rowWidth42 0
  · exact rowWidth42 1
  · exact rowWidth42 2
  · exact rowWidth42 3
  · exact rowWidth42 4
  · exact rowWidth42 5
  · exact rowWidth48 0
  · exact rowWidth48 1
  · exact rowWidth48 2
  · exact rowWidth48 3
  · exact rowWidth48 4
  · exact rowWidth48 5
  · exact rowWidth54 0
  · exact rowWidth54 1
  · exact rowWidth54 2
  · exact rowWidth54 3
  · exact rowWidth54 4
  · exact rowWidth54 5
  · exact rowWidth60 0
  · exact rowWidth60 1
  · exact rowWidth60 2
  · exact rowWidth60 3
  · exact rowWidth60 4
  · exact rowWidth60 5
theorem radialRowPhysical : ∀i:Fin 66,encodeActualRow2039 1000003 132 (radialNat i)=R5Packedr207_radialRREF2039.data.right[i.val]! := by
  intro i
  fin_cases i
  · exact rowPhysical00 0
  · exact rowPhysical00 1
  · exact rowPhysical00 2
  · exact rowPhysical00 3
  · exact rowPhysical00 4
  · exact rowPhysical00 5
  · exact rowPhysical06 0
  · exact rowPhysical06 1
  · exact rowPhysical06 2
  · exact rowPhysical06 3
  · exact rowPhysical06 4
  · exact rowPhysical06 5
  · exact rowPhysical12 0
  · exact rowPhysical12 1
  · exact rowPhysical12 2
  · exact rowPhysical12 3
  · exact rowPhysical12 4
  · exact rowPhysical12 5
  · exact rowPhysical18 0
  · exact rowPhysical18 1
  · exact rowPhysical18 2
  · exact rowPhysical18 3
  · exact rowPhysical18 4
  · exact rowPhysical18 5
  · exact rowPhysical24 0
  · exact rowPhysical24 1
  · exact rowPhysical24 2
  · exact rowPhysical24 3
  · exact rowPhysical24 4
  · exact rowPhysical24 5
  · exact rowPhysical30 0
  · exact rowPhysical30 1
  · exact rowPhysical30 2
  · exact rowPhysical30 3
  · exact rowPhysical30 4
  · exact rowPhysical30 5
  · exact rowPhysical36 0
  · exact rowPhysical36 1
  · exact rowPhysical36 2
  · exact rowPhysical36 3
  · exact rowPhysical36 4
  · exact rowPhysical36 5
  · exact rowPhysical42 0
  · exact rowPhysical42 1
  · exact rowPhysical42 2
  · exact rowPhysical42 3
  · exact rowPhysical42 4
  · exact rowPhysical42 5
  · exact rowPhysical48 0
  · exact rowPhysical48 1
  · exact rowPhysical48 2
  · exact rowPhysical48 3
  · exact rowPhysical48 4
  · exact rowPhysical48 5
  · exact rowPhysical54 0
  · exact rowPhysical54 1
  · exact rowPhysical54 2
  · exact rowPhysical54 3
  · exact rowPhysical54 4
  · exact rowPhysical54 5
  · exact rowPhysical60 0
  · exact rowPhysical60 1
  · exact rowPhysical60 2
  · exact rowPhysical60 3
  · exact rowPhysical60 4
  · exact rowPhysical60 5
theorem radialPivotNat : ∀i j:Fin 66,rawPivot i j := by
  intro i
  fin_cases i
  · exact pivotCheck00 0
  · exact pivotCheck00 1
  · exact pivotCheck00 2
  · exact pivotCheck00 3
  · exact pivotCheck00 4
  · exact pivotCheck00 5
  · exact pivotCheck06 0
  · exact pivotCheck06 1
  · exact pivotCheck06 2
  · exact pivotCheck06 3
  · exact pivotCheck06 4
  · exact pivotCheck06 5
  · exact pivotCheck12 0
  · exact pivotCheck12 1
  · exact pivotCheck12 2
  · exact pivotCheck12 3
  · exact pivotCheck12 4
  · exact pivotCheck12 5
  · exact pivotCheck18 0
  · exact pivotCheck18 1
  · exact pivotCheck18 2
  · exact pivotCheck18 3
  · exact pivotCheck18 4
  · exact pivotCheck18 5
  · exact pivotCheck24 0
  · exact pivotCheck24 1
  · exact pivotCheck24 2
  · exact pivotCheck24 3
  · exact pivotCheck24 4
  · exact pivotCheck24 5
  · exact pivotCheck30 0
  · exact pivotCheck30 1
  · exact pivotCheck30 2
  · exact pivotCheck30 3
  · exact pivotCheck30 4
  · exact pivotCheck30 5
  · exact pivotCheck36 0
  · exact pivotCheck36 1
  · exact pivotCheck36 2
  · exact pivotCheck36 3
  · exact pivotCheck36 4
  · exact pivotCheck36 5
  · exact pivotCheck42 0
  · exact pivotCheck42 1
  · exact pivotCheck42 2
  · exact pivotCheck42 3
  · exact pivotCheck42 4
  · exact pivotCheck42 5
  · exact pivotCheck48 0
  · exact pivotCheck48 1
  · exact pivotCheck48 2
  · exact pivotCheck48 3
  · exact pivotCheck48 4
  · exact pivotCheck48 5
  · exact pivotCheck54 0
  · exact pivotCheck54 1
  · exact pivotCheck54 2
  · exact pivotCheck54 3
  · exact pivotCheck54 4
  · exact pivotCheck54 5
  · exact pivotCheck60 0
  · exact pivotCheck60 1
  · exact pivotCheck60 2
  · exact pivotCheck60 3
  · exact pivotCheck60 4
  · exact pivotCheck60 5
theorem radialKernelPivotNat : ∀i j:Fin 66,rawKernelPivot i j := by
  intro i
  fin_cases i
  · exact kernelPivotCheck00 0
  · exact kernelPivotCheck00 1
  · exact kernelPivotCheck00 2
  · exact kernelPivotCheck00 3
  · exact kernelPivotCheck00 4
  · exact kernelPivotCheck00 5
  · exact kernelPivotCheck06 0
  · exact kernelPivotCheck06 1
  · exact kernelPivotCheck06 2
  · exact kernelPivotCheck06 3
  · exact kernelPivotCheck06 4
  · exact kernelPivotCheck06 5
  · exact kernelPivotCheck12 0
  · exact kernelPivotCheck12 1
  · exact kernelPivotCheck12 2
  · exact kernelPivotCheck12 3
  · exact kernelPivotCheck12 4
  · exact kernelPivotCheck12 5
  · exact kernelPivotCheck18 0
  · exact kernelPivotCheck18 1
  · exact kernelPivotCheck18 2
  · exact kernelPivotCheck18 3
  · exact kernelPivotCheck18 4
  · exact kernelPivotCheck18 5
  · exact kernelPivotCheck24 0
  · exact kernelPivotCheck24 1
  · exact kernelPivotCheck24 2
  · exact kernelPivotCheck24 3
  · exact kernelPivotCheck24 4
  · exact kernelPivotCheck24 5
  · exact kernelPivotCheck30 0
  · exact kernelPivotCheck30 1
  · exact kernelPivotCheck30 2
  · exact kernelPivotCheck30 3
  · exact kernelPivotCheck30 4
  · exact kernelPivotCheck30 5
  · exact kernelPivotCheck36 0
  · exact kernelPivotCheck36 1
  · exact kernelPivotCheck36 2
  · exact kernelPivotCheck36 3
  · exact kernelPivotCheck36 4
  · exact kernelPivotCheck36 5
  · exact kernelPivotCheck42 0
  · exact kernelPivotCheck42 1
  · exact kernelPivotCheck42 2
  · exact kernelPivotCheck42 3
  · exact kernelPivotCheck42 4
  · exact kernelPivotCheck42 5
  · exact kernelPivotCheck48 0
  · exact kernelPivotCheck48 1
  · exact kernelPivotCheck48 2
  · exact kernelPivotCheck48 3
  · exact kernelPivotCheck48 4
  · exact kernelPivotCheck48 5
  · exact kernelPivotCheck54 0
  · exact kernelPivotCheck54 1
  · exact kernelPivotCheck54 2
  · exact kernelPivotCheck54 3
  · exact kernelPivotCheck54 4
  · exact kernelPivotCheck54 5
  · exact kernelPivotCheck60 0
  · exact kernelPivotCheck60 1
  · exact kernelPivotCheck60 2
  · exact kernelPivotCheck60 3
  · exact kernelPivotCheck60 4
  · exact kernelPivotCheck60 5
theorem radialKernelFreeNat : ∀i j:Fin 66,rawKernelFree i j := by
  intro i
  fin_cases i
  · exact kernelFreeCheck00 0
  · exact kernelFreeCheck00 1
  · exact kernelFreeCheck00 2
  · exact kernelFreeCheck00 3
  · exact kernelFreeCheck00 4
  · exact kernelFreeCheck00 5
  · exact kernelFreeCheck06 0
  · exact kernelFreeCheck06 1
  · exact kernelFreeCheck06 2
  · exact kernelFreeCheck06 3
  · exact kernelFreeCheck06 4
  · exact kernelFreeCheck06 5
  · exact kernelFreeCheck12 0
  · exact kernelFreeCheck12 1
  · exact kernelFreeCheck12 2
  · exact kernelFreeCheck12 3
  · exact kernelFreeCheck12 4
  · exact kernelFreeCheck12 5
  · exact kernelFreeCheck18 0
  · exact kernelFreeCheck18 1
  · exact kernelFreeCheck18 2
  · exact kernelFreeCheck18 3
  · exact kernelFreeCheck18 4
  · exact kernelFreeCheck18 5
  · exact kernelFreeCheck24 0
  · exact kernelFreeCheck24 1
  · exact kernelFreeCheck24 2
  · exact kernelFreeCheck24 3
  · exact kernelFreeCheck24 4
  · exact kernelFreeCheck24 5
  · exact kernelFreeCheck30 0
  · exact kernelFreeCheck30 1
  · exact kernelFreeCheck30 2
  · exact kernelFreeCheck30 3
  · exact kernelFreeCheck30 4
  · exact kernelFreeCheck30 5
  · exact kernelFreeCheck36 0
  · exact kernelFreeCheck36 1
  · exact kernelFreeCheck36 2
  · exact kernelFreeCheck36 3
  · exact kernelFreeCheck36 4
  · exact kernelFreeCheck36 5
  · exact kernelFreeCheck42 0
  · exact kernelFreeCheck42 1
  · exact kernelFreeCheck42 2
  · exact kernelFreeCheck42 3
  · exact kernelFreeCheck42 4
  · exact kernelFreeCheck42 5
  · exact kernelFreeCheck48 0
  · exact kernelFreeCheck48 1
  · exact kernelFreeCheck48 2
  · exact kernelFreeCheck48 3
  · exact kernelFreeCheck48 4
  · exact kernelFreeCheck48 5
  · exact kernelFreeCheck54 0
  · exact kernelFreeCheck54 1
  · exact kernelFreeCheck54 2
  · exact kernelFreeCheck54 3
  · exact kernelFreeCheck54 4
  · exact kernelFreeCheck54 5
  · exact kernelFreeCheck60 0
  · exact kernelFreeCheck60 1
  · exact kernelFreeCheck60 2
  · exact kernelFreeCheck60 3
  · exact kernelFreeCheck60 4
  · exact kernelFreeCheck60 5
theorem radialPhysical : markData.selectedRadial (p:=1000003) radialSel=R5Packedr207_radialRREF2039.data.R 132 66 1000003 := by
  rw [radialNat_eq]
  exact actualNatMatrixRead2039 (by decide) radialNat _ (fun i j=>Nat.mod_lt _ (by decide)) radialRowWidth radialRowPhysical

theorem radialProduct : radialInv*markData.selectedRadial (p:=1000003) radialSel=radialReduced := by
  rw [radialPhysical]
  exact R5Packedr207_radialRREF2039.data_sound

theorem radialIdentity : ∀i j,radialReduced i (radialSp (.inl j))=if i=j then 1 else 0 := by
  intro i j
  change ((rawR i radialSplit.forward[j.val]!:Nat):ZMod 1000003) = if i=j then 1 else 0
  have h:=radialPivotNat i j
  unfold rawPivot at h
  rw [h]
  split <;> simp

theorem radialKernelPivot : ∀i j,radialW (radialSp (.inl i)) j= -radialReduced i (radialSp (.inr j)) := by
  intro i j
  change ((rawF radialSplit.forward[i.val]! j:Nat):ZMod 1000003) =
    -((rawR i radialSplit.forward[66+j.val]!:Nat):ZMod 1000003)
  have h:=radialKernelPivotNat i j
  unfold rawKernelPivot at h
  have hz:=congrArg (fun v:Nat=>(v:ZMod 1000003)) h
  simp only [ZMod.natCast_mod,Nat.cast_add,Nat.cast_zero] at hz
  exact eq_neg_of_add_eq_zero_left hz

theorem radialKernelFree : ∀i j,radialW (radialSp (.inr i)) j=if i=j then 1 else 0 := by
  intro i j
  change ((rawF radialSplit.forward[66+i.val]! j:Nat):ZMod 1000003) = if i=j then 1 else 0
  have h:=radialKernelFreeNat i j
  unfold rawKernelFree at h
  rw [h]
  split <;> simp
def radialChart:=markData.radialChartFromRREF (p:=1000003) radialSel radialSp radialInv radialReduced radialProduct radialIdentity
theorem radialW_eq : radialChart.W=radialW := markData.radialChartFromRREF_W radialSel radialSp radialInv radialReduced radialW radialProduct radialIdentity radialKernelPivot radialKernelFree
#print axioms radialW_eq
end
end R5ActualR2072039
end FACombo.R5

