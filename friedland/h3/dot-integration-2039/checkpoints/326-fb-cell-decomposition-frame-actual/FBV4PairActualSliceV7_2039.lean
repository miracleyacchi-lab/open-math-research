import FBV4PairSampleLiftV6_2039
import FBLocalAmbientEmbeddingV3

/- Actual local A/B/C coefficient reads into one common physical ambient
   matrix at the pair sample. The full tagged slice then follows by the
   already accepted repeated-label-safe embedding theorem. -/
namespace RectangularH3.FBOriginalV24
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
variable (c:Fin 3) (i j:V4BlockIndex c)
local notation "p" => V4PairId c i j
local notation "AE" => v4PairAE c i j
local notation "BS" => v4PairBSrc c i j
local notation "BD" => v4PairBDst c i j
local notation "OS" => v4PairOrdSrc c i j
local notation "AX" => v4axisA c
local notation "BX" => v4axisB c
local notation "Tgt" => v4PairTargetEmbedding c i j
local notation "PC" => physicalPrivateCell AX BX
local notation "FC" => physicalFreeCell AX BX
local notation "OA" => (fun q:PhysicalPrivate (Fin 6) (V4R c) (V4U c)=>AX (.inl (physicalPrivateOwner q)))
local notation "OB" => (fun q:PhysicalPrivate (Fin 6) (V4R c) (V4U c)=>BX (.inl (physicalPrivateOwner q)))

theorem v4Recv_fixed_flat (p0:Fin 19) (t:LD p0):
    (v4localRecvA p0 t=⟨v4lCp p0,(v4l_shape_gates p0).2.2.2.2.2.2.1⟩ ∧
     (v4localRecvB p0 t).val=0) ↔ t.val=v4lCp p0*(v4lt p0).width := by
  let m:=(v4lt p0).width
  have hm:0<m:=(v4l_shape_gates p0).2.2.1
  constructor
  · rintro ⟨ha,hb⟩
    have ha':t.val/m=v4lCp p0:=congrArg Fin.val ha
    have hb':t.val%m=0:=hb
    have z:=Nat.div_add_mod t.val m
    rw [ha',hb',add_zero,mul_comm] at z
    exact z.symm
  · intro h
    constructor
    · apply Fin.ext
      change t.val/m=v4lCp p0
      rw [h,Nat.mul_div_cancel _ hm]
    · change t.val%m=0
      rw [h,Nat.mul_mod_right]

theorem v4_pair_local_into_actual_slice (D:V4LocalFactors p)
    (onto:Function.Surjective (augmentMatrix (v4localA p D) (v4localB p D) (v4localCorr p D)).mulVec):
    ∃u:V4Vars c→ℂ,
      Function.Surjective (((v4PhysicalMatrix c).submatrix
        (fun r:TaggedRows (v4RowTag c) (i,j)=>r.val) id).map (MvPolynomial.eval u)).mulVec:=by
  classical
  obtain ⟨u,hx,hy,hxr,hyr⟩:=v4_pair_sample_lift c i j D
  let X:V4Ordinary c→V4A c→ℂ:=fun o a=>eval u (v4X c o a)
  let Y:V4Ordinary c→V4B c→ℂ:=fun o b=>eval u (v4Y c o b)
  let RX:V4Rad c→V4A c→ℂ:=fun l a=>eval u (v4Xr c l a)
  let RY:V4Rad c→V4B c→ℂ:=fun l b=>eval u (v4Yr c l b)
  have aRead (o:LOsrc p) (t:LU p):v4localA p D o t=
      ambientFree X Y FC (OS o) (v4PairFreeLabel c i j t):=by
    rw [ambientFree,v4PairFreeLabel_read]
    simp [v4localA,X,Y,hx,hy]
  have bRead (l:LP p) (t:LD p):v4localB p D l t=
      ambientRadial RX RY (v4PairRadLabel c i j l) (Tgt t):=by
    by_cases h:l.val<v4lNr p
    · simp [v4localB,h,ambientRadial,RX,RY,v4PairRadLabel,v4Xr,v4Yr,
        v4PairTargetEmbedding,v4PairTarget,hxr,hyr]
    · have hm:(v4lt p).marked=1:=by
        have hl:=l.isLt
        have bit:=(v4l_shape_gates p).2.2.2.2.1
        dsimp only [LP,v4lP] at hl
        omega
      have qa:AE (v4localRecvA p t)=AX (.inl (v4ReceiverMark c i j hm)) ↔
          v4localRecvA p t=⟨v4lCp p,(v4l_shape_gates p).2.2.2.2.2.2.1⟩ :=by
        rw [←v4ReceiverMark_A c i j hm]
        exact AE.injective.eq_iff
      have qb:BD (v4localRecvB p t)=BX (.inl (v4ReceiverMark c i j hm)) ↔
          (v4localRecvB p t).val=0 :=by
        rw [←v4ReceiverMark_B c i j hm ⟨0,(v4l_shape_gates p).2.2.1⟩ rfl]
        exact BD.injective.eq_iff.trans Fin.ext_iff
      have z:=v4Recv_fixed_flat p t
      by_cases ht:t.val=v4lCp p*(v4lt p).width
      · have hh:=z.mpr ht
        have ea:=qa.mpr hh.1
        have eb:=qb.mpr hh.2
        simp [v4localB,h,ht,ambientRadial,RX,RY,v4PairRadLabel,v4Xr,v4Yr,
          v4PairTargetEmbedding,v4PairTarget,ea,eb]
      · have hh:¬(v4localRecvA p t=⟨v4lCp p,(v4l_shape_gates p).2.2.2.2.2.2.1⟩ ∧
          (v4localRecvB p t).val=0):=fun e=>ht (z.mp e)
        by_cases ea:AE (v4localRecvA p t)=AX (.inl (v4ReceiverMark c i j hm))
        · have eb:BD (v4localRecvB p t)≠BX (.inl (v4ReceiverMark c i j hm)):=fun e=>hh ⟨qa.mp ea,qb.mp e⟩
          simp [v4localB,h,ht,ambientRadial,RX,RY,v4PairRadLabel,v4Xr,v4Yr,
            v4PairTargetEmbedding,v4PairTarget,ea,eb]
        · simp [v4localB,h,ht,ambientRadial,RX,RY,v4PairRadLabel,v4Xr,v4Yr,
            v4PairTargetEmbedding,v4PairTarget,ea]
  have cRead (k:LCorr p) (o:LOsrc p) (t:LD p):v4localCorr p D k o t=
      ambientCorrection X Y PC OA OB (v4PairCorrection c i j k) (OS o) (Tgt t):=by
    rcases k with ob|(oa|(pb|pa))
    · have oe:OS o=OS ob.1↔o=ob.1:=OS.injective.eq_iff
      have be:BD (v4localRecvB p t)=BD ob.2↔v4localRecvB p t=ob.2:=BD.injective.eq_iff
      simp [v4localCorr,v4PairCorrection,ambientCorrection,v4PairTargetEmbedding,v4PairTarget,X,hx,oe,be]
    · let b:LBsrc p:=⟨(v4localRecvB p t).val,by
        have eq:= (v4l_shape_gates p).2.2.2.2.2.2.2 oa.property
        have h: (v4localRecvB p t).val<(v4lt p).width:=(v4localRecvB p t).isLt
        exact lt_of_lt_of_le h (le_of_eq (congrArg V4Block.width eq).symm)⟩
      have bEq:BS b=BD (v4localRecvB p t):=v4_src_dst_B_same c i j oa.property b _ rfl
      have oe:OS o=OS oa.val.1↔o=oa.val.1:=OS.injective.eq_iff
      have ae:AE (v4localRecvA p t)=AE oa.val.2↔v4localRecvA p t=oa.val.2:=AE.injective.eq_iff
      simp [v4localCorr,v4PairCorrection,ambientCorrection,v4PairTargetEmbedding,v4PairTarget,
        Y,←bEq,hy,oe,ae,b]
    · have ae:AE (v4localRecvA p t)=AE (v4localPrivateOwner p pb.1)↔v4localRecvA p t=v4localPrivateOwner p pb.1:=AE.injective.eq_iff
      have be:BD (v4localRecvB p t)=BD pb.2↔v4localRecvB p t=pb.2:=BD.injective.eq_iff
      simp [v4localCorr,v4PairCorrection,ambientCorrection,v4PairTargetEmbedding,v4PairTarget,
        v4PairPrivate_read,v4PairPrivate_ownerA,X,Y,hx,hy,ae,be]
    · have ae:AE (v4localRecvA p t)=AE pa.val.2↔v4localRecvA p t=pa.val.2:=AE.injective.eq_iff
      have be:BD (v4localRecvB p t)=BD ⟨0,(v4l_shape_gates p).2.2.1⟩↔(v4localRecvB p t).val=0:=
        BD.injective.eq_iff.trans Fin.ext_iff
      simp [v4localCorr,v4PairCorrection,ambientCorrection,v4PairTargetEmbedding,v4PairTarget,
        v4PairPrivate_read,v4PairPrivate_ownerB,X,Y,hx,hy,ae,be]
  let col:=augmentLocalColumn OS (v4PairFreeLabel c i j) Tgt (v4PairRadLabel c i j) (v4PairCorrection c i j)
  let M:=ambientPhysicalMatrix X Y RX RY FC PC OA OB
  let L:=augmentMatrix (v4localA p D) (v4localB p D) (v4localCorr p D)
  have read:∀r k,L r k=M ((v4PairRows c i j) r).val (col k):=
    local_augment_entry_read OS (v4PairFreeLabel c i j) Tgt (v4PairRadLabel c i j) (v4PairCorrection c i j)
      (ambientFree X Y FC) (ambientRadial RX RY) (ambientCorrection X Y PC OA OB)
      (v4localA p D) (v4localB p D) (v4localCorr p D) aRead bRead cRead
  have sur:=ambient_slice_onto_of_local (v4RowTag c) (i,j) M L (v4PairRows c i j) col read onto
  refine ⟨u,?_⟩
  have mapEq: (v4PhysicalMatrix c).map (MvPolynomial.eval u)=M:=by
    exact ambientPhysicalMatrix_map (MvPolynomial.eval u) _ _ _ _ _ _ _ _
  have eq: ((v4PhysicalMatrix c).submatrix (fun r:TaggedRows (v4RowTag c) (i,j)=>r.val) id).map (MvPolynomial.eval u)=
      ambientSlice (v4RowTag c) M (i,j):=by
    ext r k
    exact congrArg (fun A=>A r.val k) mapEq
  rwa [eq]

/-- All original pair types yield all actual pair slices. No additional
    arithmetic/geometry assumption on local counts is smuggled in. -/
theorem v4_pair_slices_from_row_local
    (localWitness:∀i j:V4BlockIndex c,V4LocalWitness (V4PairId c i j)):
    ∀i0:V4BlockIndex c×V4BlockIndex c,∃u:V4Vars c→ℂ,
      Function.Surjective (((v4PhysicalMatrix c).submatrix
        (fun r:TaggedRows (v4RowTag c) i0=>r.val) id).map (MvPolynomial.eval u)).mulVec :=by
  rintro ⟨i,j⟩
  obtain ⟨D,hD⟩:=localWitness i j
  exact v4_pair_local_into_actual_slice c i j D hD

#print axioms v4Recv_fixed_flat
#print axioms v4_pair_local_into_actual_slice
#print axioms v4_pair_slices_from_row_local
end
end RectangularH3.FBOriginalV24
