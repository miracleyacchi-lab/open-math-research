import QRLocalOriginalTemplate2039

/- Exact standardized local coordinate arithmetic, generic k and shape.
   Receiver flattening uses the true original Cartesian coordinate set;
   the actual source free/private cells are disjoint. -/
namespace RectangularH3.FAOriginalQR2039
noncomputable section

theorem qrLocalRecv_inj2039 (p:QRPairSpec2039):
    Function.Injective (fun j:QRLD2039 p=>(qrlocalRecvA p j,qrlocalRecvB p j)) := by
  intro i j h
  have ha:=congrArg (fun z:QRLA2039 p×QRLBdst2039 p=>z.1.val) h
  have hb:=congrArg (fun z:QRLA2039 p×QRLBdst2039 p=>z.2.val) h
  change i.val/(qrlt p).width=j.val/(qrlt p).width at ha
  change i.val%(qrlt p).width=j.val%(qrlt p).width at hb
  apply Fin.ext
  calc
    i.val=(qrlt p).width*(i.val/(qrlt p).width)+i.val%(qrlt p).width:=
      (Nat.div_add_mod _ _).symm
    _=(qrlt p).width*(j.val/(qrlt p).width)+j.val%(qrlt p).width:=by rw [ha,hb]
    _=j.val:=Nat.div_add_mod _ _

def qrLocalRecvE2039 (p:QRPairSpec2039):QRLD2039 p≃QRLA2039 p×QRLBdst2039 p:=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨qrLocalRecv_inj2039 p,by simp [qrlD,Fintype.card_prod]⟩)

theorem qrLocalRecvE_read2039 (p:QRPairSpec2039) (d:QRLA2039 p×QRLBdst2039 p):
    (qrlocalRecvA p ((qrLocalRecvE2039 p).symm d),qrlocalRecvB p ((qrLocalRecvE2039 p).symm d))=d :=
  (qrLocalRecvE2039 p).apply_symm_apply d

theorem qrLocalFree_inj2039 (p:QRPairSpec2039):
    Function.Injective (fun j:QRLU2039 p=>(qrlocalFreeA p j,qrlocalFreeB p j)) := by
  intro i j h
  let m:ℕ:=(qrls p).width-(qrls p).marked
  have ha:=congrArg (fun z:QRLA2039 p×QRLBsrc2039 p=>z.1.val) h
  have hb:=congrArg (fun z:QRLA2039 p×QRLBsrc2039 p=>z.2.val) h
  change qrlk p+i.val/m=qrlk p+j.val/m at ha
  change (qrls p).marked+i.val%m=(qrls p).marked+j.val%m at hb
  have a:i.val/m=j.val/m:=by omega
  have b:i.val%m=j.val%m:=by omega
  apply Fin.ext
  calc
    i.val=m*(i.val/m)+i.val%m:=(Nat.div_add_mod _ _).symm
    _=m*(j.val/m)+j.val%m:=by rw [a,b]
    _=j.val:=Nat.div_add_mod _ _

theorem qrLocalPrivateNotFree2039 (p:QRPairSpec2039) (u:QRLU2039 p) (v:QRLPrivate2039 p):
    (qrlocalFreeA p u,qrlocalFreeB p u)≠(qrlocalPrivateA p v,qrlocalPrivateB p v) := by
  intro eq
  rcases v with v|v
  · have a:=congrArg (fun z:QRLA2039 p×QRLBsrc2039 p=>z.1.val) eq
    change qrlk p+u.val/((qrls p).width-(qrls p).marked)=v.1.val at a
    have hv : v.1.val < qrlk p := v.1.isLt
    have hn : qrlk p ≤ v.1.val := by
      rw [← a]
      exact Nat.le_add_right _ _
    exact (not_le_of_gt hv) hn
  · have h:=congrArg (fun z:QRLA2039 p×QRLBsrc2039 p=>z.2.val) eq
    change (qrls p).marked+u.val%((qrls p).width-(qrls p).marked)=v.2.val at h
    have hv:=v.2.isLt
    omega

theorem qrLocalMarkedCell2039 (p:QRPairSpec2039) (d:QRLD2039 p):
    (qrlocalRecvA p d=⟨qrlCp p,(qrl_shape_gates p).2.2.2.2.2.2.1⟩ ∧
      (qrlocalRecvB p d).val=0) ↔ d.val=qrlCp p*(qrlt p).width := by
  let m:=(qrlt p).width
  have hm:0<m:=(qrl_shape_gates p).2.2.1
  constructor
  · rintro ⟨ha,hb⟩
    have ha':d.val/m=qrlCp p:=congrArg Fin.val ha
    have hb':d.val%m=0:=hb
    have z:=Nat.div_add_mod d.val m
    rw [ha',hb',add_zero,mul_comm] at z
    exact z.symm
  · intro h
    constructor
    · apply Fin.ext
      change d.val/m=qrlCp p
      rw [h,Nat.mul_div_cancel _ hm]
    · change d.val%m=0
      rw [h]
      change (qrlCp p * m) % m = 0
      rw [Nat.mul_comm, Nat.mul_mod_right]

#print axioms qrLocalMarkedCell2039
#print axioms qrLocalRecv_inj2039
#print axioms qrLocalRecvE_read2039
#print axioms qrLocalFree_inj2039
#print axioms qrLocalPrivateNotFree2039
end
end RectangularH3.FAOriginalQR2039
