import FAR5ActualPackedTablesParR6MinBCMStageBlockRREFAssocMarkPacked2039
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

/-- Read the true local raw stage as one rectangular product in the
literal packed scalar index order, with the genuine original row map.
No assumption of full rank or a change of the old A_z/B_j chart. -/
def stageFactorLeft2039 (t:Fin T) :
    Matrix (Fin (S.origCount t)) (Fin E) (ZMod p) :=
  (A.dedicatedRREF (rowBlock t)).submatrix
    (fun u=>((blockEquiv k L hL).symm (S.original t u)).2) id

def stageFactorRight2039 (t:Fin T) :
    Matrix (Fin E) (Fin (S.len t)) (ZMod p) :=
  (stageColumns A.sharedKernel (gamma (p:=p) G) (rowBlock t)
      (left t) (right t) (rightBound t)).submatrix id
    (fun j=>
      let lenEq:S.len t=(right t-left t)*d:=by
        rw [Nat.sub_mul]
        have h:=hiRead t
        rw [loRead t] at h
        omega
      (blockEquiv (right t-left t) d hd).symm (Fin.cast lenEq j))

theorem rawStageTable_factors2039 (t:Fin T) :
    rawStageTable2039 A G hL hd S rowBlock left right loRead hiRead rightBound t =
       stageFactorLeft2039 A hL S rowBlock t *
       stageFactorRight2039 A G hd S rowBlock left right loRead hiRead rightBound t := by
  ext i j
  rfl

#print axioms stageFactorLeft2039
#print axioms stageFactorRight2039
#print axioms rawStageTable_factors2039
end
end FACombo.R5
