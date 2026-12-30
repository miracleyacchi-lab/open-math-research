import QRGroupedActualSourceV2_2039

/- The shared top coordinate is recovered from the ordinary leader's
   genuine B derivative and already available true unit coordinates.
   The shared private source cell is NEVER moved. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
noncomputable section
variable {K U G A Bs Bt P Q:Type*} [Field K]
variable [Fintype U] [Fintype G] [Fintype A] [Fintype Bt] [Fintype P] [Fintype Q]
variable [DecidableEq U] [DecidableEq G] [DecidableEq A] [DecidableEq Bs] [DecidableEq Bt]

/-- Actual ordinary assigned bottom coordinate contributes one unit
    group row. This uses the distinct original source label u only. -/
theorem qrActualAssignedOrdUnit2039
    (row:U→A) (col:U→Bs) (leaderCol:G→Bs) (support:G→Finset A)
    (assign:U→Option G) (cell:P→A×Bs) (owner:P→A) (pv:Q→P) (target:Q→Bt)
    (u:U) (g:G) (h:assign u=some g) (b:Bt) :
    qrGroupUnit2039 (K:=K) g (row u,b) ∈ LinearMap.range
      (qrGroupCorrLin2039 (qrGroupIncidence2039 assign)
        (qrDistinctCorrection2039 (qrActualGroupX2039 row support assign)
          (qrActualGroupY2039 col leaderCol) cell owner pv target)) := by
  let I:Matrix G U K:=qrGroupIncidence2039 assign
  let X:=qrActualGroupX2039 (K:=K) row support assign
  let Y:=qrActualGroupY2039 (K:=K) col leaderCol
  let C:=qrDistinctCorrection2039 X Y cell owner pv target
  have mem:=qrGroupCorrectionColumn_mem2039 I C (.inl (.inl u,b))
  have eq:qrGroupSum2039 I (C (.inl (.inl u,b)))=qrGroupUnit2039 (K:=K) g (row u,b):=by
    ext i d
    rw [qrDistinctOrdDY_read2039]
    rw [qrActualGroupOrdAssigned_read2039 assign u g h i]
    by_cases e:i=g <;> simp [X,qrActualGroupX2039,qrGroupUnit2039,e,Prod.ext_iff,eq_comm]
  rw [eq] at mem
  exact mem

/-- The actual leader column is the sum of its support directions minus
    the bottom directions assigned to this SAME group. In particular
    a logical choice of one remaining support direction requires no
    fictitious independent shared/private motion. -/
theorem qrActualLeaderColumn2039
    (row:U→A) (col:U→Bs) (leaderCol:G→Bs) (support:G→Finset A)
    (assign:U→Option G) (cell:P→A×Bs) (owner:P→A) (pv:Q→P) (target:Q→Bt)
    (g:G) (b:Bt) :
    let C:=qrDistinctCorrection2039 (qrActualGroupX2039 (K:=K) row support assign)
        (qrActualGroupY2039 col leaderCol) cell owner pv target
    qrGroupSum2039 (qrGroupIncidence2039 assign) (C (.inl (.inr g,b)))=
      (∑a∈support g,qrGroupUnit2039 (K:=K) g (a,b))-
      (∑u:U,if assign u=some g then qrGroupUnit2039 (K:=K) g (row u,b) else 0) := by
  classical
  dsimp only
  ext i d
  rw [qrDistinctOrdDY_read2039]
  simp only [qrGroupOrdCoeff2039,qrActualGroupX2039,Matrix.sub_apply,Matrix.sum_apply]
  by_cases hi:i=g
  · subst i
    by_cases hb:d.2=b
    · simp only [if_pos rfl,if_pos hb,mul_one,one_mul,qrGroupUnit2039,true_and,Prod.ext_iff]
      have hs:(∑a∈support g,if d.1=a then (1:K) else 0)=if d.1∈support g then 1 else 0:=by
        by_cases hm:d.1∈support g
        · rw [Finset.sum_eq_single_of_mem d.1 hm]
          · simp
          · intro a _ ne; simp [Ne.symm ne]
        · simp only [if_neg hm]
          apply Finset.sum_eq_zero
          intro a ha
          have ne:d.1≠a:=fun e=>hm (e.symm ▸ ha)
          simp [ne]
      rw [hs]
      congr 1
      apply Finset.sum_congr rfl
      intro u _
      by_cases hu:assign u=some g <;> by_cases ha:row u=d.1 <;> simp [hu,ha,eq_comm]
    · simp [hb,qrGroupUnit2039,Prod.ext_iff]
  · simp [hi,qrGroupUnit2039]

/-- If all but one of a leader's support directions are genuinely
    available, its actual ordinary B motion plus assigned bottom
    directions yields the last real coordinate. Typical use is the
    common top row, or a marked-column bottom leader with singleton
    support. -/
theorem qrActualLeaderLastUnit2039
    (row:U→A) (col:U→Bs) (leaderCol:G→Bs) (support:G→Finset A)
    (assign:U→Option G) (cell:P→A×Bs) (owner:P→A) (pv:Q→P) (target:Q→Bt)
    (g:G) (a:A) (b:Bt) (ha:a∈support g)
    (others:∀v∈support g,v≠a→qrGroupUnit2039 (K:=K) g (v,b)∈ LinearMap.range
      (qrGroupCorrLin2039 (qrGroupIncidence2039 assign)
        (qrDistinctCorrection2039 (qrActualGroupX2039 row support assign)
          (qrActualGroupY2039 col leaderCol) cell owner pv target))):
    qrGroupUnit2039 (K:=K) g (a,b)∈ LinearMap.range
      (qrGroupCorrLin2039 (qrGroupIncidence2039 assign)
        (qrDistinctCorrection2039 (qrActualGroupX2039 row support assign)
          (qrActualGroupY2039 col leaderCol) cell owner pv target)) := by
  classical
  let C:=qrDistinctCorrection2039 (qrActualGroupX2039 (K:=K) row support assign)
      (qrActualGroupY2039 col leaderCol) cell owner pv target
  let I:Matrix G U K:=qrGroupIncidence2039 assign
  let S:=LinearMap.range (qrGroupCorrLin2039 I C)
  let L:Matrix G (A×Bt) K:=qrGroupSum2039 I (C (.inl (.inr g,b)))
  let Bottom:Matrix G (A×Bt) K:=∑u:U,if assign u=some g then qrGroupUnit2039 (K:=K) g (row u,b) else 0
  let Rest:Matrix G (A×Bt) K:=∑v∈(support g).erase a,qrGroupUnit2039 (K:=K) g (v,b)
  have hL:L∈S:=qrGroupCorrectionColumn_mem2039 I C _
  have hBottom:Bottom∈S:=by
    apply Submodule.sum_mem
    intro u _
    by_cases hu:assign u=some g
    · rw [if_pos hu]
      exact qrActualAssignedOrdUnit2039 row col leaderCol support assign cell owner pv target u g hu b
    · simp [hu]
  have hRest:Rest∈S:=by
    apply Submodule.sum_mem
    intro v hv
    exact others v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv)
  have eq:L+Bottom-Rest=qrGroupUnit2039 (K:=K) g (a,b):=by
    change qrGroupSum2039 I (C (.inl (.inr g,b)))+Bottom-Rest=_
    rw [qrActualLeaderColumn2039]
    change ((∑v∈support g,qrGroupUnit2039 (K:=K) g (v,b))-Bottom)+Bottom-Rest=_
    rw [sub_add_cancel]
    have split:Rest+qrGroupUnit2039 (K:=K) g (a,b)=
        ∑v∈support g,qrGroupUnit2039 (K:=K) g (v,b):=Finset.sum_erase_add _ _ ha
    rw [←split]
    abel
  rw [←eq]
  exact S.sub_mem (S.add_mem hL hBottom) hRest

#print axioms qrActualAssignedOrdUnit2039
#print axioms qrActualLeaderColumn2039
#print axioms qrActualLeaderLastUnit2039
end
end RectangularH3.FBOriginalV24
