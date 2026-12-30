import R5ActualR192PureRadialChunkValid
import R5ActualR192PureCellForwardBound2039
import R5ActualR192PureCellForwardInverse2039
import R5ActualR192PureCellBackwardFromForward2039
import R5ActualR192Prime2039
import FAR5ActualRadialRREFTable2039
import FAR5LiteralIndexCertificatesV32039
import FAR5PackedActualRowIdentificationV22039
import R5Packedr192_radialRREF2039
open Matrix
open RectangularH3.FBOriginalV24
namespace FACombo.R5.R5ActualR1922039
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨prime192⟩
def cellIndex : IndexEmbeddingData2039 := ⟨cellForward,cellBackward⟩
theorem cellIndex_ok : cellIndex.equivValid 273 273 :=
  ⟨⟨cellForwardBound,cellForwardInverse⟩,cellBackwardBound,cellBackwardInverse⟩

def markData : ActualMarkData2039 (a:=13) (b:=21) (r:=192) (n0:=81) (W0:=162) (out:=111) where
  labels:=finSumFinEquiv
  cells:=cellIndex.cellEquiv (by decide) cellIndex_ok
  activeX:=fun i j=>Int.ofNat ((Xrows[i.val]!)[j.val]!)
  activeY:=fun i j=>Int.ofNat ((Yrows[i.val]!)[j.val]!)

def radialSel : Fin 81≃Fin 81:=Equiv.refl _
def radialSp : Fin 81⊕Fin 81≃Fin 162:=finSumFinEquiv

theorem pureEncode_eq (B n:Nat) (v:Fin n→Nat) :
    pureEncode192 B n v=encodeActualRow2039 B n v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pureEncode192,encodeActualRow2039,ih]

theorem radialRightPack_eq : radialRightPack=R5Packedr192_radialRREF2039.data.right:=rfl
theorem radialRREFPack_eq : radialRREFPack=R5Packedr192_radialRREF2039.data.rem:=rfl

theorem radialNat_eq :
    markData.selectedRadial (p:=1009) radialSel=natRectMatrix 1009 radialNat := by
  ext i j
  change ((Int.ofNat ((Xrows[i.val]!)[cellForward[j.val]!%13]!):Int):ZMod 1009) *
    ((Int.ofNat ((Yrows[i.val]!)[cellForward[j.val]!/13]!):Int):ZMod 1009)=
    ((radialNat i j:Nat):ZMod 1009)
  simp [radialNat,ZMod.natCast_mod]
def radialInv := R5Packedr192_radialRREF2039.data.L 81 81 1009
def radialReduced := R5Packedr192_radialRREF2039.data.result 81 162 1009
def radialW : Matrix (Fin 162) (Fin 81) (ZMod 1009) := natRectMatrix 1009 (fun i j=>radixDigit 1009 Fpack[i.val]! j)
theorem radialPhysical : markData.selectedRadial (p:=1009) radialSel=R5Packedr192_radialRREF2039.data.R 162 81 1009 := by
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

theorem radialProduct : radialInv*markData.selectedRadial (p:=1009) radialSel=radialReduced := by
  rw [radialPhysical]
  exact R5Packedr192_radialRREF2039.data_sound

theorem radialIdentity : ∀i j,radialReduced i (radialSp (.inl j))=if i=j then 1 else 0 := by
  intro i j
  have h:=radialPivotNat i j
  unfold rawPivot rawR at h
  rw [radialRREFPack_eq] at h
  change (((R5Packedr192_radialRREF2039.data.rem[i.val]! / 1009^j.val)%1009 : Nat):ZMod 1009)=if i=j then 1 else 0
  rw [h]
  split <;> simp

theorem radialKernelPivot : ∀i j,radialW (radialSp (.inl i)) j= -radialReduced i (radialSp (.inr j)) := by
  intro i j
  have h:=radialKernelPivotNat i j
  unfold rawKernelPivot rawR at h
  rw [radialRREFPack_eq] at h
  change ((rawF i.val j:Nat):ZMod 1009)=
    -((((R5Packedr192_radialRREF2039.data.rem[i.val]! / 1009^(81+j.val))%1009 : Nat):ZMod 1009))
  have hz:=congrArg (fun v:Nat=>(v:ZMod 1009)) h
  simp only [ZMod.natCast_mod,Nat.cast_add,Nat.cast_zero] at hz
  simpa only [ZMod.natCast_mod] using (eq_neg_of_add_eq_zero_left hz)

theorem radialKernelFree : ∀i j,radialW (radialSp (.inr i)) j=if i=j then 1 else 0 := by
  intro i j
  change ((rawF (81+i.val) j:Nat):ZMod 1009)=if i=j then 1 else 0
  have h:=radialKernelFreeNat i j
  unfold rawKernelFree at h
  rw [h]
  split <;> simp
def radialChart:=markData.radialChartFromRREF (p:=1009) radialSel radialSp radialInv radialReduced radialProduct radialIdentity
theorem radialW_eq : radialChart.W=radialW := markData.radialChartFromRREF_W radialSel radialSp radialInv radialReduced radialW radialProduct radialIdentity radialKernelPivot radialKernelFree
#print axioms radialW_eq
end
end FACombo.R5.R5ActualR1922039

