import R5ActualR207PureRadialValid2039
import R5ActualR207PureCellForwardBound2039
import R5ActualR207PureCellForwardInverse2039
import R5ActualR207PureCellBackwardBound2039
import R5ActualR207PureCellBackwardInverse2039
import R5ActualR207Prime2039
import FAR5ActualRadialRREFTable2039
import FAR5LiteralIndexCertificatesV32039
import FAR5PackedActualRowIdentificationV22039
import R5Packedr207_radialRREF2039
open Matrix
open RectangularH3.FBOriginalV24
namespace FACombo.R5.R5ActualR2072039
noncomputable section
local instance : Fact (Nat.Prime 1000003) := ⟨prime207⟩
def cellIndex : IndexEmbeddingData2039 := ⟨cellForward,cellBackward⟩
theorem cellIndex_ok : cellIndex.equivValid 273 273 :=
  ⟨⟨cellForwardBound,cellForwardInverse⟩,cellBackwardBound,cellBackwardInverse⟩

def markData : ActualMarkData2039 (a:=13)(b:=21)(r:=207)(n0:=66)(W0:=132)(out:=141) where
  labels:=finSumFinEquiv
  cells:=cellIndex.cellEquiv (by decide) cellIndex_ok
  activeX:=fun i j=>Int.ofNat ((Xrows[i.val]!)[j.val]!)
  activeY:=fun i j=>Int.ofNat ((Yrows[i.val]!)[j.val]!)

def radialSel : Fin 66≃Fin 66:=Equiv.refl _
def radialSp : Fin 66⊕Fin 66≃Fin 132:=finSumFinEquiv

theorem pureEncode_eq (B n:Nat) (v:Fin n→Nat) :
    pureEncode207 B n v=encodeActualRow2039 B n v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pureEncode207,encodeActualRow2039,ih]

theorem radialRightPack_eq : radialRightPack=R5Packedr207_radialRREF2039.data.right:=rfl
theorem radialRREFPack_eq : radialRREFPack=R5Packedr207_radialRREF2039.data.rem:=rfl

theorem radialNat_eq :
    markData.selectedRadial (p:=1000003) radialSel=natRectMatrix 1000003 radialNat := by
  ext i j
  change ((Int.ofNat ((Xrows[i.val]!)[cellForward[j.val]!%13]!):Int):ZMod 1000003) *
    ((Int.ofNat ((Yrows[i.val]!)[cellForward[j.val]!/13]!):Int):ZMod 1000003)=
    ((radialNat i j:Nat):ZMod 1000003)
  simp [radialNat,ZMod.natCast_mod]
def radialInv := R5Packedr207_radialRREF2039.data.L 66 66 1000003
def radialReduced := R5Packedr207_radialRREF2039.data.result 66 132 1000003
def radialW : Matrix (Fin 132) (Fin 66) (ZMod 1000003) := natRectMatrix 1000003 (fun i j=>radixDigit 1000003 Fpack[i.val]! j)
theorem radialPhysical : markData.selectedRadial (p:=1000003) radialSel=R5Packedr207_radialRREF2039.data.R 132 66 1000003 := by
  rw [radialNat_eq]
  apply actualNatMatrixRead2039 (by decide)
  · intro i j
    exact Nat.mod_lt _ (by decide)
  · intro i
    rw [←radialRightPack_eq]
    exact radialRowWidth i
  · intro i
    rw [←radialRightPack_eq,←pureEncode_eq]
    exact radialRowPhysical i

theorem radialProduct : radialInv*markData.selectedRadial (p:=1000003) radialSel=radialReduced := by
  rw [radialPhysical]
  exact R5Packedr207_radialRREF2039.data_sound

theorem radialIdentity : ∀i j,radialReduced i (radialSp (.inl j))=if i=j then 1 else 0 := by
  intro i j
  have h:=radialPivotNat i j
  unfold rawPivot rawR at h
  rw [radialRREFPack_eq] at h
  change (((R5Packedr207_radialRREF2039.data.rem[i.val]! / 1000003^j.val)%1000003 : Nat):ZMod 1000003)=if i=j then 1 else 0
  rw [h]
  split <;> simp

theorem radialKernelPivot : ∀i j,radialW (radialSp (.inl i)) j= -radialReduced i (radialSp (.inr j)) := by
  intro i j
  have h:=radialKernelPivotNat i j
  unfold rawKernelPivot rawR at h
  rw [radialRREFPack_eq] at h
  change ((rawF i.val j:Nat):ZMod 1000003)=
    -((((R5Packedr207_radialRREF2039.data.rem[i.val]! / 1000003^(66+j.val))%1000003 : Nat):ZMod 1000003))
  have hz:=congrArg (fun v:Nat=>(v:ZMod 1000003)) h
  simp only [ZMod.natCast_mod,Nat.cast_add,Nat.cast_zero] at hz
  exact eq_neg_of_add_eq_zero_left hz

theorem radialKernelFree : ∀i j,radialW (radialSp (.inr i)) j=if i=j then 1 else 0 := by
  intro i j
  change ((rawF (66+i.val) j:Nat):ZMod 1000003)=if i=j then 1 else 0
  have h:=radialKernelFreeNat i j
  unfold rawKernelFree at h
  rw [h]
  split <;> simp
def radialChart:=markData.radialChartFromRREF (p:=1000003) radialSel radialSp radialInv radialReduced radialProduct radialIdentity
theorem radialW_eq : radialChart.W=radialW := markData.radialChartFromRREF_W radialSel radialSp radialInv radialReduced radialW radialProduct radialIdentity radialKernelPivot radialKernelFree
#print axioms radialW_eq
end
end FACombo.R5.R5ActualR2072039

