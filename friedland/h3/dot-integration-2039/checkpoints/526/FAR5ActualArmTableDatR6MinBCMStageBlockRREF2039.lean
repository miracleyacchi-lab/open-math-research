import FAR5RestrictedArmAndStageProductsVR6MinBCMStageBlock2039
import FAR5ActualRREFReadV22039

open Matrix
open scoped BigOperators
namespace FACombo.R5
noncomputable section
variable {K : Type*} [Field K]
variable {a b r n0 W0 out E q k d L : ℕ}
variable {X:Fin r→Fin a→K} {Y:Fin r→Fin b→K}
variable (C : RestrictedRadialChart (n0:=n0) (W0:=W0) (out:=out) (e:=E) X Y)
variable (W : Matrix (Fin W0) (Fin E) K)
variable (shared:Fin q↪Fin r) (dedicated:Fin k↪Fin r)

/-- Actual true physical arm restricted to the original M.2 allowed
cells. Its literal table is checked only on W0 coordinates. -/
def selectedArmTable2039 (t:Fin r) (sel:Fin L↪Arm a b) : Matrix (Fin L) (Fin W0) K :=
  (armRows X Y t).submatrix sel (fun i=>C.cellSplit (.inl i))

theorem selectedArmTable_product (hW:C.W=W) (t:Fin r) (sel:Fin L↪Arm a b) :
    ((armRows X Y t).submatrix sel id)*C.F=selectedArmTable2039 C t sel*W := by
  change ((armRows X Y t).submatrix sel id)*C.F=
    ((armRows X Y t).submatrix sel (fun i=>C.cellSplit (.inl i)))*W
  exact (C.selectedArmProjected t sel).trans (congrArg
    (fun H=>((armRows X Y t).submatrix sel (fun i=>C.cellSplit (.inl i)))*H) hW)

/-- Literal selected owner rows and old RREF and kernel tables. The
single left-inverse/RREF product per owner simultaneously justifies its
kernel chart and all physically used columns; the unused rows need no
separate rank proof. -/
structure OwnerArmTable2039 where
  sharedSelection : Fin q→(Fin L↪Arm a b)
  split : Fin q→(Fin L⊕Fin d≃Fin E)
  inverse : Fin q→Matrix (Fin L) (Fin L) K
  sharedRREF : Fin q→Matrix (Fin L) (Fin E) K
  sharedKernel : Fin q→Matrix (Fin E) (Fin d) K
  sharedProduct : ∀i,inverse i*(selectedArmTable2039 C (shared i) (sharedSelection i)*W)=sharedRREF i
  sharedPivot : ∀i u v,sharedRREF i u (split i (.inl v))=if u=v then 1 else 0
  sharedKernelPivot : ∀i u v,sharedKernel i (split i (.inl u)) v= -sharedRREF i u (split i (.inr v))
  sharedKernelFree : ∀i u v,sharedKernel i (split i (.inr u)) v=if u=v then 1 else 0
  dedicatedSelection : Fin k→(Fin L↪Arm a b)
  dedicatedMix : Fin k→Matrix (Fin L) (Fin L) K
  dedicatedRREF : Fin k→Matrix (Fin L) (Fin E) K
  dedicatedProduct : ∀i,dedicatedMix i*(selectedArmTable2039 C (dedicated i) (dedicatedSelection i)*W)=dedicatedRREF i

namespace OwnerArmTable2039
variable {C W shared dedicated}
variable (D:OwnerArmTable2039 (L:=L) (d:=d) C W shared dedicated) (hW:C.W=W)

/-- Actual owner arm charts derived from the one true common radial
chart and exact selected row products. -/
def charts : ArmCharts (L:=L) (d:=d) (X:=X) (Y:=Y) C.F shared dedicated where
  sharedSelection:=D.sharedSelection
  split:=D.split
  inverse:=D.inverse
  inverseEq:=by
    intro i
    apply pivotInverse_of_actualRREF _ _ _ (D.sharedRREF i)
    · rw [selectedArmTable_product C W hW]
      exact D.sharedProduct i
    · exact D.sharedPivot i
  dedicatedSelection:=D.dedicatedSelection

/-- Same actual chart columns equal the supplied original old kernel
basis in the literal pivot/free order. -/
theorem charts_B (i:Fin q) : (D.charts hW).B i=D.sharedKernel i := by
  unfold ArmCharts.B
  change kernelChart (((armRows X Y (shared i)).submatrix (D.sharedSelection i) id)*C.F)
    (D.split i) (D.inverse i)=_
  apply kernelChart_eq_table _ _ _ (D.sharedRREF i)
  · rw [selectedArmTable_product C W hW]
    exact D.sharedProduct i
  · exact D.sharedKernelPivot i
  · exact D.sharedKernelFree i

/-- Same actual dedicated mixed rows projected to the common radial
coordinates equal the supplied RREF rows. This is an actual row
mixture proof, not a comparison of arbitrary column spans. -/
theorem charts_A (i:Fin k) :
    ((D.charts hW).mixedA D.dedicatedMix i)*C.F=D.dedicatedRREF i := by
  unfold ArmCharts.mixedA ArmCharts.A
  change (D.dedicatedMix i*((armRows X Y (dedicated i)).submatrix (D.dedicatedSelection i) id))*C.F=_
  rw [Matrix.mul_assoc,selectedArmTable_product C W hW]
  exact D.dedicatedProduct i

/-- The whole actual reduced systematic equation matrix has exactly
the original old A_z and B_j table reads. No need to evaluate the
constructed dependent chart when checking a local stage. -/
theorem reducedRead (γ:Matrix (Fin k) (Fin q) K) (i:Fin k×Fin L) (j:Fin q×Fin d) :
    reducedCoupling C.F (D.charts hW).B ((D.charts hW).mixedA D.dedicatedMix) γ i j =
      γ i.1 j.1*(D.dedicatedRREF i.1*D.sharedKernel j.1) i.2 j.2 := by
  unfold reducedCoupling
  rw [D.charts_A hW,D.charts_B hW]

#print axioms charts
#print axioms charts_B
#print axioms charts_A
#print axioms reducedRead
end OwnerArmTable2039
end
end FACombo.R5
