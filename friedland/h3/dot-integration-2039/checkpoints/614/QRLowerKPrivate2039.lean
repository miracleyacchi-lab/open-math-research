import QRLowerKCoordinates2039
namespace RectangularH3.FAOriginalQR2039
noncomputable section

def qrLowerKeep (p:QRPairSpec2039) (k':ℕ) (v:QRLPrivate2039 p):Prop :=
  match v with | .inl x=>x.1.val<k' | .inr _=>True
def qrKeepPrivate (p:QRPairSpec2039) (k':ℕ) (hk':2≤k') (hle:k'≤qrlk p)
    (v:QRLPrivate2039 p) (h:qrLowerKeep p k' v):QRLPrivate2039 (qrLowerK p k' hk' hle) := by
  rcases v with ⟨i,b⟩|⟨i,b⟩
  · exact .inl (⟨i.val,h⟩,b)
  · refine .inr (⟨qrlk p+i.val-k',?_⟩,b)
    have ht:=i.isLt
    change i.val<qrla p-qrlk p at ht
    have hp:qrlk p≤qrla p:=p.gate.1
    change qrlk p+i.val-k'<qrla p-k'
    omega
theorem qrKeepA (p:QRPairSpec2039) (k':ℕ) (hk':2≤k') (hle:k'≤qrlk p) (v:QRLPrivate2039 p) (h:qrLowerKeep p k' v) :
    qrlocalPrivateA (qrLowerK p k' hk' hle) (qrKeepPrivate p k' hk' hle v h)=qrlocalPrivateA p v := by
  rcases v with ⟨i,b⟩|⟨i,b⟩
  · rfl
  · apply Fin.ext
    change k'+(qrlk p+i.val-k')=qrlk p+i.val
    omega
theorem qrKeepB (p:QRPairSpec2039) (k':ℕ) (hk':2≤k') (hle:k'≤qrlk p) (v:QRLPrivate2039 p) (h:qrLowerKeep p k' v) :
    qrlocalPrivateB (qrLowerK p k' hk' hle) (qrKeepPrivate p k' hk' hle v h)=qrlocalPrivateB p v := by
  rcases v with ⟨i,b⟩|⟨i,b⟩ <;> rfl
theorem qrKeepOwner (p:QRPairSpec2039) (k':ℕ) (hk':2≤k') (hle:k'≤qrlk p) (v:QRLPrivate2039 p) (h:qrLowerKeep p k' v) :
    qrlocalPrivateOwner (qrLowerK p k' hk' hle) (qrKeepPrivate p k' hk' hle v h)=qrlocalPrivateOwner p v := by
  rcases v with ⟨i,b⟩|⟨i,b⟩ <;> rfl
theorem qrRemovedA (p:QRPairSpec2039) (k':ℕ) (v:QRLPrivate2039 p) (h:¬qrLowerKeep p k' v) : k'≤(qrlocalPrivateA p v).val := by
  rcases v with ⟨i,b⟩|⟨i,b⟩
  · change ¬i.val<k' at h
    change k'≤i.val
    omega
  · exact False.elim (h True.intro)
theorem qrRemovedB (p:QRPairSpec2039) (k':ℕ) (v:QRLPrivate2039 p) (h:¬qrLowerKeep p k' v) : (qrls p).marked≤(qrlocalPrivateB p v).val := by
  rcases v with ⟨i,b⟩|⟨i,b⟩
  · change (qrls p).marked≤(qrls p).marked+b.val
    omega
  · exact False.elim (h True.intro)
theorem qrPAkeep (p:QRPairSpec2039) (k':ℕ) (hk':2≤k') (x:QRLPrivA2039 p) : qrLowerKeep p k' x.val.1 := by
  rcases x with ⟨⟨v,u⟩,hx⟩
  rcases v with ⟨i,b⟩|⟨i,b⟩
  · change i.val<k'
    have he:=hx.2
    change i.val=qrlCp p at he
    have hc:qrlCp p≤1:=by unfold qrlCp; split <;> omega
    omega
  · trivial
def qrLowerPA (p:QRPairSpec2039) (k':ℕ) (hk':2≤k') (hle:k'≤qrlk p) (x:QRLPrivA2039 p):QRLPrivA2039 (qrLowerK p k' hk' hle) :=
  ⟨(qrKeepPrivate p k' hk' hle x.val.1 (qrPAkeep p k' hk' x),x.val.2),
    ⟨x.property.1,by rw [qrKeepOwner]; exact x.property.2⟩⟩
#print axioms qrKeepA
#print axioms qrKeepB
#print axioms qrKeepOwner
#print axioms qrPAkeep
end
end RectangularH3.FAOriginalQR2039
