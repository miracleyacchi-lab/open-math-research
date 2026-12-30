import FAR5ActualArmTableDatR6MinBCMStageBlockRREFAssoc2039

open Matrix
open scoped BigOperators
namespace FACombo.R5
noncomputable section
variable {K : Type*} [Field K]
variable {a b r n0 W0 out E q k d L : ℕ}
variable {X:Fin r→Fin a→K} {Y:Fin r→Fin b→K}
variable {C : RestrictedRadialChart (n0:=n0) (W0:=W0) (out:=out) (e:=E) X Y}
variable {W:Matrix (Fin W0) (Fin E) K}
variable {shared:Fin q↪Fin r} {dedicated:Fin k↪Fin r}
namespace OwnerArmTable2039
variable (D:OwnerArmTable2039 (L:=L) (d:=d) C W shared dedicated) (hW:C.W=W)
variable (γ:Matrix (Fin k) (Fin q) K)

/-- One actual original stage's raw L×((hi−lo)d) rows, stored by
one matrix product with literal gamma-weighted shared kernel columns.
This read exactly matches the genuine common projected matrix. -/
theorem stageRows_read (i:Fin k) (lo hi:ℕ) (h:hi≤q)
    (u:Fin L) (v:Fin (hi-lo)×Fin d) :
    (D.dedicatedRREF i*stageColumns D.sharedKernel γ i lo hi h) u v =
      reducedCoupling C.F (D.charts hW).B ((D.charts hW).mixedA D.dedicatedMix) γ
        (i,u) (⟨lo+v.1.val,by have hv:=v.1.isLt;omega⟩,v.2) := by
  rw [D.reducedRead hW]
  let j : Fin q := ⟨lo+v.1.val,by have hv:=v.1.isLt;omega⟩
  change (∑t:Fin E,D.dedicatedRREF i u t*(γ i j*D.sharedKernel j t v.2))=
    γ i j*∑t:Fin E,D.dedicatedRREF i u t*D.sharedKernel j t v.2
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  ring

variable {T:ℕ}
/-- Each actual raw recorded stage row uses exactly its original row
block and contiguous scalar-column interval. The window-to-block
identity is arithmetic and independent of any matrix entries. -/
theorem stageActual_read (hL:0<L) (hd:0<d)
    (S:BandedStageData (K:=K) (m:=k*L) (n:=q*d) (T:=T))
    (rowBlock:Fin T→Fin k) (left right:Fin T→ℕ)
    (rowRead:∀s v,((blockEquiv k L hL).symm (S.original s v)).1=rowBlock s)
    (loRead:∀s,S.lo s=left s*d)
    (hiRead:∀s,S.lo s+S.len s=right s*d)
    (rightBound:∀s,right s≤q)
    (t:Fin T) (u:Fin (S.origCount t)) (j:Fin (S.len t)) :
    let lenEq : S.len t=(right t-left t)*d := by
      rw [Nat.sub_mul]
      have he:=hiRead t
      rw [loRead t] at he
      omega
    let v := (blockEquiv (right t-left t) d hd).symm (Fin.cast lenEq j)
    flatBlock hL hd (reducedCoupling C.F (D.charts hW).B ((D.charts hW).mixedA D.dedicatedMix) γ)
      (S.original t u) (S.window t j) =
      (D.dedicatedRREF (rowBlock t)*stageColumns D.sharedKernel γ (rowBlock t)
        (left t) (right t) (rightBound t))
        ((blockEquiv k L hL).symm (S.original t u)).2 v := by
  let lenEq:S.len t=(right t-left t)*d:=by
    rw [Nat.sub_mul]
    have he:=hiRead t
    rw [loRead t] at he
    omega
  let v:Fin (right t-left t)×Fin d:=(blockEquiv (right t-left t) d hd).symm (Fin.cast lenEq j)
  let col:Fin q×Fin d:=(⟨left t+v.1.val,by
    have hv:=v.1.isLt
    have hb:=rightBound t
    omega⟩,v.2)
  have hc:(blockEquiv q d hd).symm (S.window t j)=col := by
    apply (blockEquiv q d hd).injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    have he := bandColumnOffset (q:=q) (d:=d) (left t) (right t) (rightBound t) hd (Fin.cast lenEq j)
    change (blockEncode q d col).val=left t*d+j.val at he
    change S.lo t+j.val=(blockEncode q d col).val
    rw [loRead t]
    exact he.symm
  change reducedCoupling C.F (D.charts hW).B ((D.charts hW).mixedA D.dedicatedMix) γ
    ((blockEquiv k L hL).symm (S.original t u)) ((blockEquiv q d hd).symm (S.window t j))=_
  rw [hc]
  have hr : (blockEquiv k L hL).symm (S.original t u)=
      (rowBlock t,((blockEquiv k L hL).symm (S.original t u)).2) :=
    Prod.ext (rowRead t u) rfl
  rw [hr]
  exact (D.stageRows_read hW γ (rowBlock t) (left t) (right t) (rightBound t)
    ((blockEquiv k L hL).symm (S.original t u)).2 v).symm

#print axioms stageRows_read
#print axioms stageActual_read
end OwnerArmTable2039
end
end FACombo.R5
