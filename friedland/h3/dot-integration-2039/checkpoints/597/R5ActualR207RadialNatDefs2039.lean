import R5ActualR207RadialDataV22039
import R5Packedr207_radialRREF2039
import FAR5ActualRadialRREFTable2039
open Matrix
open RectangularH3.FBOriginalV24
namespace FACombo.R5
namespace R5ActualR2072039
noncomputable section
local instance : Fact (Nat.Prime 1000003) := ⟨prime207⟩
def radialInv := R5Packedr207_radialRREF2039.data.L 66 66 1000003
def radialReduced := R5Packedr207_radialRREF2039.data.result 66 132 1000003
/-- Direct original active physical product, pure natural arithmetic.
The same actual cell/label restrictions are read via literal equiv. -/
def radialNat (i:Fin 66) (j:Fin 132) : Nat :=
  (((Xrows[radialSelection.forward[i.val]!]!)[cellIndex.forward[j.val]!%13]! *
    (Yrows[radialSelection.forward[i.val]!]!)[cellIndex.forward[j.val]!/13]!) % 1000003)

theorem radialNat_eq :
    markData.selectedRadial (p:=1000003) radialSel=natRectMatrix 1000003 radialNat := by
  ext i j
  change ((Int.ofNat ((Xrows[radialSelection.forward[i.val]!]!)[cellIndex.forward[j.val]!%13]!):Int):ZMod 1000003) *
    ((Int.ofNat ((Yrows[radialSelection.forward[i.val]!]!)[cellIndex.forward[j.val]!/13]!):Int):ZMod 1000003)=
    ((radialNat i j:Nat):ZMod 1000003)
  simp [radialNat,ZMod.natCast_mod]

def rawR (i:Fin 66) (j:Nat) : Nat :=
  (R5Packedr207_radialRREF2039.data.rem[i.val]! / 1000003^j)%1000003

def rawF (i:Nat) (j:Fin 66) : Nat :=
  (Fpack[i]! / 1000003^j.val)%1000003

def rawPivot (i j:Fin 66) : Prop :=
  rawR i radialSplit.forward[j.val]! = if i=j then 1 else 0

def rawKernelPivot (i j:Fin 66) : Prop :=
  (rawF radialSplit.forward[i.val]! j + rawR i radialSplit.forward[66+j.val]!)%1000003=0

def rawKernelFree (i j:Fin 66) : Prop :=
  rawF radialSplit.forward[66+i.val]! j=if i=j then 1 else 0

instance (i j:Fin 66) : Decidable (rawPivot i j) := by unfold rawPivot;infer_instance
instance (i j:Fin 66) : Decidable (rawKernelPivot i j) := by unfold rawKernelPivot;infer_instance
instance (i j:Fin 66) : Decidable (rawKernelFree i j) := by unfold rawKernelFree;infer_instance

#print axioms radialNat_eq
end
end R5ActualR2072039
end FACombo.R5

