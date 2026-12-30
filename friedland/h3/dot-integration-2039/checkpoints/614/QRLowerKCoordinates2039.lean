import QRLocalOriginalTemplate2039
namespace RectangularH3.FAOriginalQR2039
noncomputable section

def qrLowerK (p:QRPairSpec2039) (k':ℕ) (hk':2≤k') (hle:k'≤qrlk p) : QRPairSpec2039 :=
  { p with k:=k', hk:=hk', gate:=⟨hle.trans p.gate.1,p.gate.2⟩ }
def qrRowMajor {r c:ℕ} (i:Fin r) (j:Fin c) : Fin (r*c) :=
  ⟨i.val*c+j.val,by
    have h1 : i.val*c+j.val < (i.val+1)*c := by
      rw [Nat.add_mul,one_mul]
      exact Nat.add_lt_add_left j.isLt _
    exact h1.trans_le (Nat.mul_le_mul_right c i.isLt)⟩
theorem qrRowMajor_div {r c:ℕ} (i:Fin r) (j:Fin c) (hc:0<c) : (qrRowMajor i j).val/c=i.val := by
  change (i.val*c+j.val)/c=i.val
  rw [Nat.mul_comm i.val c,Nat.mul_add_div hc,Nat.div_eq_of_lt j.isLt,add_zero]
theorem qrRowMajor_mod {r c:ℕ} (i:Fin r) (j:Fin c) : (qrRowMajor i j).val%c=j.val := by
  change (i.val*c+j.val)%c=j.val
  rw [Nat.mul_comm i.val c,Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt]
def qrFreeAt (p:QRPairSpec2039) (i:QRLA2039 p) (b:QRLBsrc2039 p) (hi:qrlk p≤i.val) (hb:(qrls p).marked≤b.val) : QRLU2039 p :=
  qrRowMajor (r:=qrla p-qrlk p) (c:=(qrls p).width-(qrls p).marked)
    ⟨i.val-qrlk p,by have h:=i.isLt; change i.val<qrla p at h; omega⟩
    ⟨b.val-(qrls p).marked,by have h:=b.isLt; change b.val<(qrls p).width at h; omega⟩
theorem qrFreeAt_A (p:QRPairSpec2039) (i:QRLA2039 p) (b:QRLBsrc2039 p) (hi:qrlk p≤i.val) (hb:(qrls p).marked≤b.val) : qrlocalFreeA p (qrFreeAt p i b hi hb)=i := by
  apply Fin.ext
  change qrlk p+(qrFreeAt p i b hi hb).val/((qrls p).width-(qrls p).marked)=i.val
  unfold qrFreeAt
  rw [qrRowMajor_div _ _ (qrl_shape_gates p).2.2.2.2.2.1]
  omega
theorem qrFreeAt_B (p:QRPairSpec2039) (i:QRLA2039 p) (b:QRLBsrc2039 p) (hi:qrlk p≤i.val) (hb:(qrls p).marked≤b.val) : qrlocalFreeB p (qrFreeAt p i b hi hb)=b := by
  apply Fin.ext
  change (qrls p).marked+(qrFreeAt p i b hi hb).val%((qrls p).width-(qrls p).marked)=b.val
  unfold qrFreeAt
  rw [qrRowMajor_mod]
  omega
def qrRecvAt (p:QRPairSpec2039) (i:QRLA2039 p) (b:QRLBdst2039 p) : QRLD2039 p := qrRowMajor i b
theorem qrRecvAt_A (p:QRPairSpec2039) (i:QRLA2039 p) (b:QRLBdst2039 p) : qrlocalRecvA p (qrRecvAt p i b)=i := by
  apply Fin.ext
  exact qrRowMajor_div i b (qrl_shape_gates p).2.2.1
theorem qrRecvAt_B (p:QRPairSpec2039) (i:QRLA2039 p) (b:QRLBdst2039 p) : qrlocalRecvB p (qrRecvAt p i b)=b := by
  apply Fin.ext
  exact qrRowMajor_mod i b
theorem qrRecvAt_self (p:QRPairSpec2039) (j:QRLD2039 p) : qrRecvAt p (qrlocalRecvA p j) (qrlocalRecvB p j)=j := by
  apply Fin.ext
  change j.val/(qrlt p).width*(qrlt p).width+j.val%(qrlt p).width=j.val
  simpa [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div j.val (qrlt p).width
theorem qrRecvAt_eq_iff (p:QRPairSpec2039) (j:QRLD2039 p) (i:QRLA2039 p) (b:QRLBdst2039 p) : j=qrRecvAt p i b ↔ qrlocalRecvA p j=i ∧ qrlocalRecvB p j=b := by
  constructor
  · rintro rfl
    exact ⟨qrRecvAt_A p i b,qrRecvAt_B p i b⟩
  · rintro ⟨ha,hb⟩
    have e:=qrRecvAt_self p j
    rw [ha,hb] at e
    exact e.symm
#print axioms qrFreeAt_A
#print axioms qrFreeAt_B
#print axioms qrRecvAt_eq_iff
end
end RectangularH3.FAOriginalQR2039
