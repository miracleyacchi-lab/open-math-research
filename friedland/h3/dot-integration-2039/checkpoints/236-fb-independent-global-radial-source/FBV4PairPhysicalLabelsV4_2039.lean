import FBV4PairCoordinateMapsV4_2039

/- Exact full local free/radial/private direction labels embedded into the
   original single physical global ambient.  Every local correction is
   one of the globally allowed physical motions. -/
namespace RectangularH3.FBOriginalV24
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
local notation "MK" => Fin 6
variable (c:Fin 3) (i j:V4BlockIndex c)
local notation "p" => V4PairId c i j
local notation "AE" => v4PairAE c i j
local notation "BS" => v4PairBSrc c i j
local notation "BD" => v4PairBDst c i j
local notation "OS" => v4PairOrdSrc c i j
local notation "AX" => v4axisA c
local notation "BX" => v4axisB c

def v4SourceMark (h:(v4ls p).marked=1):MK:=
  v4MarkOfBlock c i (by rw [←v4pair_src_eq c i j];exact h)
def v4ReceiverMark (h:(v4lt p).marked=1):MK:=
  v4MarkOfBlock c j (by rw [←v4pair_dst_eq c i j];exact h)

theorem v4SourceMark_A (h:(v4ls p).marked=1):
    AE (v4LocalAjoin p (.inl 0))=AX (.inl (v4SourceMark c i j h)):=by
  rw [v4PairAE_mark,v4pair_source_perm_read c i j _ (v4markOfBlock_read c i _)]
theorem v4ReceiverMark_A (h:(v4lt p).marked=1):
    AE ⟨v4lCp p,(v4l_shape_gates p).2.2.2.2.2.2.1⟩=AX (.inl (v4ReceiverMark c i j h)):=by
  have a: (⟨v4lCp p,(v4l_shape_gates p).2.2.2.2.2.2.1⟩:LA p)=
    v4LocalAjoin p (.inl (if i=j then 0 else 1)):=by
    apply Fin.ext
    simp [v4lCp,v4pair_same_eq,v4LocalAjoin]
    split <;> rfl
  rw [a,v4PairAE_mark,v4pair_receiver_perm_read c i j _ (v4markOfBlock_read c j _)]

theorem v4SrcB_cell (b:LBsrc p):
    (v4BEquiv c).symm (BS b)=⟨i,v4PairLocalSrcB c i j b⟩ := by
  simp [v4PairBSrc,v4PairBSrcE,v4BlockBE,sigmaSliceEquiv]
theorem v4DstB_cell (b:LBdst p):
    (v4BEquiv c).symm (BD b)=⟨j,v4PairLocalDstB c i j b⟩ := by
  simp [v4PairBDst,v4PairBDstE,v4BlockBE,sigmaSliceEquiv]

/-- A true nonmarked B coordinate in the source block is in the actual
    complement of ALL six mark columns, not a separately chosen basis. -/
theorem v4SourceB_not_mark (b:LBsrc p) (hb:(v4ls p).marked≤b.val):
    ∀k:MK,v4markB c k≠(v4BEquiv c).symm (BS b) := by
  intro k eq
  rw [v4SrcB_cell] at eq
  have eqi:v4markBlock c k=i:=congrArg Sigma.fst eq
  have eqb:0=b.val:=congrArg (fun x:V4BCells c=>x.2.val) eq
  have m:(v4block c i).marked=1:=(v4mark_of_block c i).mpr ⟨k,eqi⟩
  rw [←v4pair_src_eq c i j] at m
  omega

def v4SourceBLabel (b:LBsrc p) (hb:(v4ls p).marked≤b.val):V4U c:=
  (v4unmarkedB c).symm ⟨(v4BEquiv c).symm (BS b),v4SourceB_not_mark c i j b hb⟩

theorem v4SourceBLabel_read (b:LBsrc p) (hb:(v4ls p).marked≤b.val):
    BX (.inr (v4SourceBLabel c i j b hb))=BS b:=by
  simp [v4SourceBLabel,v4axisB,receiverCoordEquiv]

theorem v4SourceMark_B (h:(v4ls p).marked=1) (b:LBsrc p) (hb:b.val=0):
    BS b=BX (.inl (v4SourceMark c i j h)):=by
  rw [←v4BCell_mark_read]
  apply (v4BEquiv c).symm.injective
  rw [v4SrcB_cell,Equiv.symm_apply_apply]
  have hi:v4markBlock c (v4SourceMark c i j h)=i:=v4markOfBlock_eq c i _
  cases hi
  apply congrArg (Sigma.mk _)
  apply Fin.ext
  exact hb

theorem v4ReceiverMark_B (h:(v4lt p).marked=1) (b:LBdst p) (hb:b.val=0):
    BD b=BX (.inl (v4ReceiverMark c i j h)):=by
  rw [←v4BCell_mark_read]
  apply (v4BEquiv c).symm.injective
  rw [v4DstB_cell,Equiv.symm_apply_apply]
  have hj:v4markBlock c (v4ReceiverMark c i j h)=j:=v4markOfBlock_eq c j _
  cases hj
  apply congrArg (Sigma.mk _)
  apply Fin.ext
  exact hb

def v4Tail (r:Fin (v4la p-6)):V4R c:=
  Fin.cast (congrArg (fun n=>n-6) (v4pair_a_eq c i j)) r

def v4FreeTail (u:LU p):Fin(v4la p-6):=
  ⟨(v4localFreeA p u).val-6,by
    have h:6≤(v4localFreeA p u).val:=by simp [v4localFreeA]
    omega⟩

def v4PairFreeLabel (u:LU p):V4R c×V4U c:=
  (v4Tail c i j (v4FreeTail c i j u),
    v4SourceBLabel c i j (v4localFreeB p u) (by simp [v4localFreeB]))

theorem v4PairFreeLabel_read (u:LU p):
    physicalFreeCell AX BX (v4PairFreeLabel c i j u)=
      (AE (v4localFreeA p u),BS (v4localFreeB p u)):=by
  have a:v4localFreeA p u=v4LocalAjoin p (.inr (v4FreeTail c i j u)):=by
    apply Fin.ext
    simp [v4LocalAjoin,v4FreeTail,v4localFreeA]
  rw [a,v4PairAE_tail]
  exact Prod.ext rfl (v4SourceBLabel_read c i j _ _)

def v4PrivateBIndex (q:Fin 6×Fin ((v4ls p).width-(v4ls p).marked)):LBsrc p:=
  v4localPrivateB p (.inl q)
theorem v4PrivateMarkedH (q:Fin (v4la p-6)×Fin (v4ls p).marked):(v4ls p).marked=1:=by
  have h:0<(v4ls p).marked:=Nat.zero_lt_of_lt q.2.isLt
  have h1:=(v4l_shape_gates p).2.2.2.1
  omega

def v4PairPrivate (q:LPrivate p):PhysicalPrivate MK (V4R c) (V4U c):=
  match q with
  | .inl t=>.inl (v4PairMarkPerm c i j t.1,v4SourceBLabel c i j (v4PrivateBIndex c i j t)
      (by simp [v4PrivateBIndex,v4localPrivateB]))
  | .inr t=>.inr (v4Tail c i j t.1,v4SourceMark c i j (v4PrivateMarkedH c i j t))

theorem v4PairPrivate_read (q:LPrivate p):
    physicalPrivateCell AX BX (v4PairPrivate c i j q)=
      (AE (v4localPrivateA p q),BS (v4localPrivateB p q)) := by
  rcases q with t|t
  · change (AX (.inl (v4PairMarkPerm c i j t.1)),BX (.inr (v4SourceBLabel c i j (v4PrivateBIndex c i j t) _)))=_
    rw [v4SourceBLabel_read]
    have a:v4localPrivateA p (.inl t)=v4LocalAjoin p (.inl t.1):=Fin.ext rfl
    rw [a,v4PairAE_mark]
    rfl
  · have a:v4localPrivateA p (.inr t)=v4LocalAjoin p (.inr t.1):=Fin.ext rfl
    rw [a,v4PairAE_tail]
    have b:(v4localPrivateB p (.inr t)).val=0:=by
      have h:=v4PrivateMarkedH c i j t
      change t.2.val=0
      omega
    rw [v4SourceMark_B c i j (v4PrivateMarkedH c i j t) _ b]
    rfl

theorem v4PairPrivate_ownerA (q:LPrivate p):
    AX (.inl (physicalPrivateOwner (v4PairPrivate c i j q)))=AE (v4localPrivateOwner p q):=by
  rcases q with t|t
  · have a:v4localPrivateOwner p (.inl t)=v4LocalAjoin p (.inl t.1):=Fin.ext rfl
    rw [a,v4PairAE_mark]
    rfl
  · have a:v4localPrivateOwner p (.inr t)=v4LocalAjoin p (.inl 0):=Fin.ext rfl
    rw [a,v4SourceMark_A c i j (v4PrivateMarkedH c i j t)]
    rfl

/-- Receiver-owner private A directions exist only at a true marked
    receiver.  Its B column is exactly the same owner's original mark. -/
theorem v4PairPrivate_ownerB (q:LPrivA p):
    BX (.inl (physicalPrivateOwner (v4PairPrivate c i j q.val.1)))=
      BD ⟨0,(v4l_shape_gates p).2.2.1⟩ := by
  have a:v4localPrivateOwner p q.val.1=⟨v4lCp p,(v4l_shape_gates p).2.2.2.2.2.2.1⟩:=Fin.ext q.property.2
  have ae:=v4PairPrivate_ownerA c i j q.val.1
  rw [a,v4ReceiverMark_A c i j q.property.1] at ae
  have m:physicalPrivateOwner (v4PairPrivate c i j q.val.1)=v4ReceiverMark c i j q.property.1:=
    Sum.inl.inj (AX.injective ae)
  rw [m,v4ReceiverMark_B c i j q.property.1 _ rfl]

def v4PairRadLabel (l:LP p):V4Rad c:=
  if h:l.val<v4lNr p then v4labelEquiv c (.inr ((v4PairOrdDstE c i j ⟨l.val,h⟩).val))
  else v4labelEquiv c (.inl (v4ReceiverMark c i j (by
    have hl:=l.isLt
    have bit:=(v4l_shape_gates p).2.2.2.2.1
    dsimp only [LP,v4lP] at hl
    omega)))

def v4PairCorrection (h:LCorr p):AmbientDirection (V4Ordinary c) (V4A c) (V4B c)
    (PhysicalPrivate MK (V4R c) (V4U c)):=
  match h with
  | .inl ob=>.inl (OS ob.1,BD ob.2)
  | .inr (.inl oa)=>.inr (.inl (OS oa.val.1,AE oa.val.2))
  | .inr (.inr (.inl pb))=>.inr (.inr (.inl (v4PairPrivate c i j pb.1,BD pb.2)))
  | .inr (.inr (.inr pa))=>.inr (.inr (.inr (v4PairPrivate c i j pa.val.1,AE pa.val.2)))

#print axioms v4PairFreeLabel_read
#print axioms v4PairPrivate_read
#print axioms v4PairPrivate_ownerA
#print axioms v4PairPrivate_ownerB
end
end RectangularH3.FBOriginalV24
