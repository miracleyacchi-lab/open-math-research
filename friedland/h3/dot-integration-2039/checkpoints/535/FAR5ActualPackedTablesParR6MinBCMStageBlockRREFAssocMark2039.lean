import FAR5ActualStageTableReaR6MinBCMStageBlockRREFAssoc2039
import FAR5ActualBandedParR6MinBCMStageBlockAssocMark2039
import FAR5BandedPackedStageReadR6Stage2039

open Matrix
namespace FACombo.R5
noncomputable section
variable {a b r q k p n0 W0 out E d L T : ℕ}
variable [Fact (Nat.Prime p)]
variable {marks:(Fin q⊕Fin k)↪Fin r}
variable {x:FACombo.ZRows r a} {y:FACombo.ZRows r b}
variable {radial:RestrictedRadialChart (n0:=n0) (W0:=W0) (out:=out) (e:=E)
    (castX (p:=p) x) (castY (p:=p) y)}
variable {R:Matrix (Fin W0) (Fin E) (ZMod p)}
variable (A:OwnerArmTable2039 (L:=L) (d:=d) radial R (sharedMarks marks) (dedicatedMarks marks))
variable (G:FACombo.ZRows k q)
variable (hL:0<L) (hd:0<d)
variable (S:BandedStageData (K:=ZMod p) (m:=k*L) (n:=q*d) (T:=T))
variable (rowBlock:Fin T→Fin k) (left right:Fin T→ℕ)
variable (loRead:∀s,S.lo s=left s*d) (hiRead:∀s,S.lo s+S.len s=right s*d)
variable (rightBound:∀s,right s≤q)

/-- Actual original local stage product in literal scalar-column order.
This is computed from old owner RREF/arm-kernel rows already proved to
read the true physical chart. -/
def rawStageTable2039 (t:Fin T) :
    Matrix (Fin (S.origCount t)) (Fin (S.len t)) (ZMod p) := fun u j =>
  let lenEq:S.len t=(right t-left t)*d:=by
    rw [Nat.sub_mul]
    have h:=hiRead t
    rw [loRead t] at h
    omega
  let v:Fin (right t-left t)×Fin d:=(blockEquiv (right t-left t) d hd).symm (Fin.cast lenEq j)
  (A.dedicatedRREF (rowBlock t)*stageColumns A.sharedKernel (gamma (p:=p) G)
      (rowBlock t) (left t) (right t) (rightBound t))
    ((blockEquiv k L hL).symm (S.original t u)).2 v

/-- Whole original Part from one common literal radial chart, actual
owner table identities and the finite packed band-pivot products. The
only remaining per-instance checks are actual entries and integer
matrix-product identities on genuine original labels. -/
theorem part_of_actual_packed_tables2039 (hR:radial.W=R)
    (rowRead:∀s v,((blockEquiv k L hL).symm (S.original s v)).1=rowBlock s)
    (mask:∀s j,gamma (p:=p) G (rowBlock s) j≠0→left s≤j.val ∧ j.val<right s)
    (packedProduct:∀t,S.packedCoef t*S.packedInput t
      (rawStageTable2039 A G hL hd S rowBlock left right loRead hiRead rightBound t)=S.localU t) :
      FACombo.Part a b r (q+k) k := by
  apply part_of_actual_banded_original2039 marks G x y radial (A.charts hR) A.dedicatedMix
    hL hd S rowBlock left right rowRead loRead hiRead mask
  intro t
  apply S.product_of_packed _ t (rawStageTable2039 A G hL hd S rowBlock left right loRead hiRead rightBound t)
  · intro i j
    exact (A.stageActual_read hR (gamma (p:=p) G) hL hd S rowBlock left right rowRead loRead hiRead
      rightBound t i j).symm
  · exact packedProduct t

#print axioms rawStageTable2039
#print axioms part_of_actual_packed_tables2039
end
end FACombo.R5
