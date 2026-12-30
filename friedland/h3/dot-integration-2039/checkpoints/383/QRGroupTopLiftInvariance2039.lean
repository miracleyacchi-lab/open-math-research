import QRGroupedActualSource2039

/- Same-block support lemma. Arbitrarily vary actual top lifts on
   NONLEADER source points, and subtract their assigned sum from the
   real leader. Source free-pivot rows and TRUE projected private
   coordinate sums remain unchanged. This is a single physical source
   tuple (later also its own receiver), not an independent quotient. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
noncomputable section
variable {K U G A Bs:Type*} [Field K]
variable [Fintype U] [DecidableEq U] [DecidableEq G] [DecidableEq A] [DecidableEq Bs]

def qrLiftedGroupX2039 (row:U→A) (support:G→Finset A)
    (assign:U→Option G) (lift:U→A→K):U⊕G→A→K
  | .inl u,a=>qrActualGroupX2039 row support assign (.inl u) a+lift u a
  | .inr g,a=>qrActualGroupX2039 row support assign (.inr g) a-
      ∑u:U,qrGroupIncidence2039 (K:=K) assign g u*lift u a

theorem qrLiftedGroupFreeX2039 (row:U→A) (support:G→Finset A)
    (assign:U→Option G) (lift:U→A→K)
    (zeroBottom:∀u v,lift u (row v)=0)
    (o:U⊕G) (u:U):
    qrLiftedGroupX2039 row support assign lift o (row u)=
      qrActualGroupX2039 row support assign o (row u) := by
  rcases o with i|g
  · simp [qrLiftedGroupX2039,zeroBottom]
  · simp [qrLiftedGroupX2039,zeroBottom]

theorem qrLiftedGroupFreeRead2039
    (row:U→A) (col:U→Bs) (leaderCol:G→Bs) (support:G→Finset A)
    (assign:U→Option G) (lift:U→A→K)
    (zeroBottom:∀u v,lift u (row v)=0)
    (cellInj:Function.Injective (fun u=>(row u,col u)))
    (align:∀u g,assign u=some g→col u=leaderCol g)
    (disj:∀u g,col u=leaderCol g→row u∉support g)
    (o:U⊕G) (u:U):
    qrLiftedGroupX2039 row support assign lift o (row u)*
      qrActualGroupY2039 (K:=K) col leaderCol o (col u)=
      qrGroupFree2039 (qrGroupIncidence2039 assign) o u := by
  rw [qrLiftedGroupFreeX2039 row support assign lift zeroBottom]
  exact qrActualGroupFree_read2039 row col leaderCol support assign cellInj align disj o u

/-- True projected private product coefficient is exactly invariant
    under the actual shared top-lift variation, because each assigned
    nonleader and its leader have the SAME physical source B column. -/
theorem qrLiftedGroupPrivateInvariant2039 {P:Type*}
    (row:U→A) (col:U→Bs) (leaderCol:G→Bs) (support:G→Finset A)
    (assign:U→Option G) (lift:U→A→K) (cell:P→A×Bs)
    (align:∀u g,assign u=some g→col u=leaderCol g)
    (g:G) (p:P):
    qrGroupPrivCoeff2039 (qrGroupIncidence2039 assign)
      (qrLiftedGroupX2039 row support assign lift)
      (qrActualGroupY2039 col leaderCol) cell g p =
    qrGroupPrivCoeff2039 (qrGroupIncidence2039 assign)
      (qrActualGroupX2039 row support assign)
      (qrActualGroupY2039 col leaderCol) cell g p := by
  let I:Matrix G U K:=qrGroupIncidence2039 assign
  let X:=qrActualGroupX2039 (K:=K) row support assign
  let Y:=qrActualGroupY2039 (K:=K) col leaderCol
  let a:=(cell p).1
  let b:=(cell p).2
  change (X (.inr g) a-(∑u:U,I g u*lift u a))*Y (.inr g) b+
      (∑u:U,I g u*((X (.inl u) a+lift u a)*Y (.inl u) b))=
    X (.inr g) a*Y (.inr g) b+(∑u:U,I g u*(X (.inl u) a*Y (.inl u) b))
  have cancel:(∑u:U,(I g u*lift u a)*Y (.inr g) b)=
      (∑u:U,I g u*(lift u a*Y (.inl u) b)):=by
    apply Finset.sum_congr rfl
    intro u _
    by_cases h:assign u=some g
    · have e:col u=leaderCol g:=align u g h
      simp [I,qrGroupIncidence2039,Y,qrActualGroupY2039,h,e]
    · simp [I,qrGroupIncidence2039,h]
  rw [sub_mul,Finset.sum_mul,cancel]
  simp_rw [add_mul,mul_add]
  rw [Finset.sum_add_distrib]
  ring

theorem qrLiftedGroupPrivateRead2039 {P:Type*}
    (row:U→A) (col:U→Bs) (leaderCol:G→Bs) (support:G→Finset A)
    (assign:U→Option G) (lift:U→A→K) (cell:P→A×Bs)
    (align:∀u g,assign u=some g→col u=leaderCol g)
    (notFree:∀u p,(row u,col u)≠cell p)
    (g:G) (p:P):
    qrGroupPrivCoeff2039 (qrGroupIncidence2039 assign)
      (qrLiftedGroupX2039 row support assign lift)
      (qrActualGroupY2039 col leaderCol) cell g p =
      if (cell p).1∈support g ∧ (cell p).2=leaderCol g then 1 else 0 := by
  rw [qrLiftedGroupPrivateInvariant2039 row col leaderCol support assign lift cell align]
  exact qrActualGroupPrivate_read2039 row col leaderCol support assign cell align notFree g p

#print axioms qrLiftedGroupFreeX2039
#print axioms qrLiftedGroupFreeRead2039
#print axioms qrLiftedGroupPrivateInvariant2039
#print axioms qrLiftedGroupPrivateRead2039
end
end RectangularH3.FBOriginalV24
