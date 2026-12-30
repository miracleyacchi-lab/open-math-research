import QRDistinctGroupCorrectionV2_2039

/- Actual original source points for the group construction. Each
   ordinary nonleader is a literal original free Cartesian coordinate
   tensor; each leader is a genuine pure product with one physical B
   coordinate, actual top support and minus its assigned bottom basis
   vectors. No independent arbitrary projected group matrix is given. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
noncomputable section
variable {K U G A Bs:Type*} [Field K]
variable [Fintype U] [DecidableEq U] [DecidableEq G] [DecidableEq A] [DecidableEq Bs]

def qrGroupIncidence2039 (assign:U→Option G) : Matrix G U K :=
  fun g u=>if assign u=some g then 1 else 0

def qrActualGroupX2039 (row:U→A) (support:G→Finset A) (assign:U→Option G) :
    U⊕G→A→K
  | .inl u,a=>if row u=a then 1 else 0
  | .inr g,a=>(if a∈support g then 1 else 0)-
      ∑u:U,if assign u=some g ∧ row u=a then 1 else 0

def qrActualGroupY2039 (col:U→Bs) (leaderCol:G→Bs) : U⊕G→Bs→K
  | .inl u,b=>if col u=b then 1 else 0
  | .inr g,b=>if leaderCol g=b then 1 else 0

/-- Source A0 is exactly its actual free-coordinate restriction:
    identity on each ordinary nonleader, negative genuine incidence
    on each ordinary leader. The hypotheses only describe the literal
    disjoint physical cell set and group assignment. -/
theorem qrActualGroupFree_read2039
    (row:U→A) (col:U→Bs) (leaderCol:G→Bs) (support:G→Finset A)
    (assign:U→Option G)
    (cellInj:Function.Injective (fun u=>(row u,col u)))
    (align:∀u g,assign u=some g→col u=leaderCol g)
    (disj:∀u g,col u=leaderCol g→row u∉support g)
    (o:U⊕G) (u:U):
    qrActualGroupX2039 (K:=K) row support assign o (row u)*
      qrActualGroupY2039 (K:=K) col leaderCol o (col u)=
      qrGroupFree2039 (qrGroupIncidence2039 assign) o u := by
  classical
  rcases o with v|g
  · by_cases h:v=u
    · subst v; simp [qrActualGroupX2039,qrActualGroupY2039,qrGroupFree2039]
    · by_cases ha:row v=row u
      · have hb:col v≠col u:=fun hb=>h (cellInj (Prod.ext ha hb))
        simp [qrActualGroupX2039,qrActualGroupY2039,qrGroupFree2039,h,ha,hb]
      · simp [qrActualGroupX2039,qrActualGroupY2039,qrGroupFree2039,h,ha]
  · by_cases hc:col u=leaderCol g
    · have hn:row u∉support g:=disj u g hc
      simp only [qrActualGroupX2039,qrActualGroupY2039,hc.symm,if_true,mul_one,
        if_neg hn,zero_sub,qrGroupFree2039,qrGroupIncidence2039]
      congr 1
      rw [Finset.sum_eq_single u]
      · simp
      · intro v _ ne
        have n:¬(assign v=some g ∧ row v=row u):=by
          rintro ⟨hv,ha⟩
          have hb:col v=col u:=(align v g hv).trans hc.symm
          exact ne (cellInj (Prod.ext ha hb))
        simp [n]
      · simp
    · have hn:assign u≠some g:=fun hu=>hc (align u g hu)
      simp [qrActualGroupX2039,qrActualGroupY2039,qrGroupFree2039,qrGroupIncidence2039,
        Ne.symm hc,hn]

/-- Actual projected private-coordinate coefficient. On a genuinely
    non-free source cell, all ordinary nonleader products vanish. The
    remaining coefficient is exactly the leader's support bit in its
    own source column. This is true also for marked-column bottom
    leaders; no source-private coordinate overlaps a free cell. -/
theorem qrActualGroupPrivate_read2039 {P:Type*}
    (row:U→A) (col:U→Bs) (leaderCol:G→Bs) (support:G→Finset A)
    (assign:U→Option G) (cell:P→A×Bs)
    (align:∀u g,assign u=some g→col u=leaderCol g)
    (notFree:∀u p,(row u,col u)≠cell p)
    (g:G) (p:P):
    qrGroupPrivCoeff2039 (K:=K) (qrGroupIncidence2039 assign)
      (qrActualGroupX2039 row support assign) (qrActualGroupY2039 col leaderCol) cell g p =
      if (cell p).1∈support g ∧ (cell p).2=leaderCol g then 1 else 0 := by
  classical
  have h (u:U):qrActualGroupX2039 (K:=K) row support assign (.inl u) (cell p).1*
      qrActualGroupY2039 col leaderCol (.inl u) (cell p).2=0:=by
    by_cases hr:row u=(cell p).1
    · have hc:col u≠(cell p).2:=fun hc=>notFree u p (Prod.ext hr hc)
      simp [qrActualGroupX2039,qrActualGroupY2039,hr,hc]
    · simp [qrActualGroupX2039,qrActualGroupY2039,hr]
  simp only [qrGroupPrivCoeff2039,h,mul_zero,Finset.sum_const_zero,add_zero]
  by_cases hc:(cell p).2=leaderCol g
  · have sump: (∑u:U,if assign u=some g ∧ row u=(cell p).1 then (1:K) else 0)=0:=by
      apply Finset.sum_eq_zero
      intro u _
      have hn:¬(assign u=some g ∧ row u=(cell p).1):=by
        rintro ⟨hu,hr⟩
        exact notFree u p (Prod.ext hr ((align u g hu).trans hc.symm))
      simp [hn]
    simp [qrActualGroupX2039,qrActualGroupY2039,hc,hc.symm,sump]
  · simp [qrActualGroupX2039,qrActualGroupY2039,hc,Ne.symm hc]

theorem qrActualGroupOrdAssigned_read2039 (assign:U→Option G) (u:U) (g:G)
    (hu:assign u=some g) (i:G):
    qrGroupOrdCoeff2039 (K:=K) (qrGroupIncidence2039 assign) i (.inl u)=
      if i=g then 1 else 0 := by
  by_cases h:i=g <;> simp [qrGroupOrdCoeff2039,qrGroupIncidence2039,hu,h,Ne.symm h]

#print axioms qrActualGroupFree_read2039
#print axioms qrActualGroupPrivate_read2039
#print axioms qrActualGroupOrdAssigned_read2039
end
end RectangularH3.FBOriginalV24
