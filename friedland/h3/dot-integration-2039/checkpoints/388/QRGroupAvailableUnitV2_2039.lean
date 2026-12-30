import QRGroupLeaderUnitV2_2039

/- Pure finite structural availability predicate for a genuine distinct
   source group. Its witness labels are the physical ordinary/private
   labels, not a projected rank count. All four branches are justified
   by actual source reads and the real elementary correction bank. -/
namespace RectangularH3.FBOriginalV24
open Matrix
noncomputable section
variable {K U G A Bs Bt P Q:Type*} [Field K]
variable [Fintype U] [Fintype G] [Fintype A] [Fintype Bt] [Fintype P] [Fintype Q]
variable [DecidableEq U] [DecidableEq G] [DecidableEq A] [DecidableEq Bs] [DecidableEq Bt]

def qrPrivateUnique2039 (leaderCol:G→Bs) (support:G→Finset A) (cell:P→A×Bs)
    (g:G) (p:P):Prop :=
  ∀i:G,((cell p).1∈support i ∧ (cell p).2=leaderCol i)↔i=g

def qrPrivateAvailableRow2039 (leaderCol:G→Bs) (support:G→Finset A)
    (cell:P→A×Bs) (owner:P→A) (g:G) (a:A):Prop :=
  ∃p:P,owner p=a ∧ qrPrivateUnique2039 leaderCol support cell g p

def QRGroupAvailable2039 (row:U→A) (leaderCol:G→Bs) (support:G→Finset A)
    (assign:U→Option G) (cell:P→A×Bs) (owner:P→A) (pv:Q→P) (target:Q→Bt)
    (g:G) (d:A×Bt):Prop :=
  (∃u:U,assign u=some g ∧ row u=d.1) ∨
  qrPrivateAvailableRow2039 leaderCol support cell owner g d.1 ∨
  (d.1∈support g ∧ ∀a∈support g,a≠d.1→qrPrivateAvailableRow2039 leaderCol support cell owner g a) ∨
  (∃q:Q,target q=d.2 ∧ qrPrivateUnique2039 leaderCol support cell g (pv q))

/-- The finite structural predicate ensures the TRUE projected
    elementary group-coordinate matrix belongs to the ACTUAL correction
    range. For the shared-top last-unit case only the ordinary leader
    derivative is used after eliminating already available private rows. -/
theorem qrGroupAvailableUnit2039
    (row:U→A) (col:U→Bs) (leaderCol:G→Bs) (support:G→Finset A)
    (assign:U→Option G) (cell:P→A×Bs) (owner:P→A) (pv:Q→P) (target:Q→Bt)
    (align:∀u g,assign u=some g→col u=leaderCol g)
    (notFree:∀u p,(row u,col u)≠cell p)
    (g:G) (d:A×Bt)
    (av:QRGroupAvailable2039 row leaderCol support assign cell owner pv target g d):
    qrGroupUnit2039 (K:=K) g d∈LinearMap.range
      (qrGroupCorrLin2039 (qrGroupIncidence2039 assign)
        (qrDistinctCorrection2039 (qrActualGroupX2039 row support assign)
          (qrActualGroupY2039 col leaderCol) cell owner pv target)) := by
  classical
  let I:Matrix G U K:=qrGroupIncidence2039 assign
  let X:=qrActualGroupX2039 (K:=K) row support assign
  let Y:=qrActualGroupY2039 (K:=K) col leaderCol
  let C:=qrDistinctCorrection2039 X Y cell owner pv target
  have coefficient (p:P) (h:qrPrivateUnique2039 leaderCol support cell g p) (i:G):
      qrGroupPrivCoeff2039 I X Y cell i p=if i=g then 1 else 0:=by
    change qrGroupPrivCoeff2039 (qrGroupIncidence2039 assign)
      (qrActualGroupX2039 row support assign) (qrActualGroupY2039 col leaderCol) cell i p=_
    rw [qrActualGroupPrivate_read2039 row col leaderCol support assign cell align notFree]
    simp only [h i]
  have privateRow (a:A) (h:qrPrivateAvailableRow2039 leaderCol support cell owner g a):
      qrGroupUnit2039 (K:=K) g (a,d.2)∈LinearMap.range (qrGroupCorrLin2039 I C):=by
    obtain ⟨p,hp,hc⟩:=h
    have z:=qrDistinctPrivDY_unit2039 I X Y cell owner pv target p d.2 g (coefficient p hc)
    rw [hp] at z
    exact z
  rcases av with ⟨u,hu,he⟩|h|⟨ha,others⟩|⟨q,hq,hc⟩
  · have z:=qrActualAssignedOrdUnit2039 (K:=K) row col leaderCol support assign cell owner pv target u g hu d.2
    rw [he] at z
    exact z
  · exact privateRow d.1 h
  · exact qrActualLeaderLastUnit2039 row col leaderCol support assign cell owner pv target g d.1 d.2 ha
      (fun a ha ne=>privateRow a (others a ha ne))
  · have z:=qrDistinctPrivDX_unit2039 I X Y cell owner pv target q d.1 g (coefficient (pv q) hc)
    rw [hq] at z
    exact z

#print axioms qrGroupAvailableUnit2039
end
end RectangularH3.FBOriginalV24
