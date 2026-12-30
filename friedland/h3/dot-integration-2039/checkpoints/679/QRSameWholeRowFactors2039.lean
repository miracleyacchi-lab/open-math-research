import QRLocalPairBasicReadsV3_2039
import QRGroupedRowEliminationV3_2039
import Mathlib.Data.Fintype.CardEmbedding
namespace RectangularH3.FAOriginalQR2039
open Matrix RectangularH3.FBOriginalV24
noncomputable section
variable (p:QRPairSpec2039)
local notation "A" => QRLA2039 p
local notation "Bs" => QRLBsrc2039 p
local notation "Bt" => QRLBdst2039 p
local notation "U" => QRLU2039 p
local notation "G" => Fin (qrlNo p-qrlU p)
local notation "N" => QRLOsrc2039 p
local notation "Bpos" => {b:Bt//0<b.val}
def qrWholeOrdE (hU:qrlU p≤qrlNo p):U⊕G≃N := Fintype.equivOfCardEq (by
  simp only [Fintype.card_sum,Fintype.card_fin]
  omega)
def qrWholeDstOrd (hs:qrlsame p=true) (l:QRLOdst2039 p):N:=⟨l.val,by
  have e: qrls p=qrlt p:=(qrl_shape_gates p).2.2.2.2.2.2.2 hs
  have h:l.val<qrlNr p:=l.isLt
  change l.val<qrlNo p
  simpa [qrlNr,qrlNo,e] using h⟩
def qrWholeDstB (hs:qrlsame p=true) (b:Bt):Bs:=⟨b.val,by
  have e:qrls p=qrlt p:=(qrl_shape_gates p).2.2.2.2.2.2.2 hs
  have h:b.val<(qrlt p).width:=b.isLt
  change b.val<(qrls p).width
  simpa [e] using h⟩
def qrWholeBottom (hD:qrlNo p-qrlU p≤qrla p-qrlk p) (g:G):A:=⟨qrlk p+g.val,by
  have hg:=g.isLt
  have hk:= (qrl_shape_gates p).1
  change qrlk p+g.val<qrla p
  omega⟩
theorem qrWholeBottom_inj (hD:qrlNo p-qrlU p≤qrla p-qrlk p):Function.Injective (qrWholeBottom p hD):=by
  intro g g' e
  apply Fin.ext
  have h:=congrArg Fin.val e
  change qrlk p+g.val=qrlk p+g'.val at h
  omega
def qrWholeX (hD:qrlNo p-qrlU p≤qrla p-qrlk p):U⊕G→A→ℂ
  | .inl u,i=>if i=qrlocalFreeA p u then 1 else 0
  | .inr g,i=>if i=qrWholeBottom p hD g then -1 else 0
def qrWholeY : U⊕G→Bs→ℂ
  | .inl u,b=>if b=qrlocalFreeB p u then 1 else 0
  | .inr _,_=>1
def qrWholeFactors (hs:qrlsame p=true) (hD:qrlNo p-qrlU p≤qrla p-qrlk p) (oe:U⊕G≃N):QRLocalFactors2039 p where
  X l:=qrWholeX p hD (oe.symm l)
  Y l:=qrWholeY p (oe.symm l)
  RX l:=qrWholeX p hD (oe.symm (qrWholeDstOrd p hs l))
  RY l b:=qrWholeY p (oe.symm (qrWholeDstOrd p hs l)) (qrWholeDstB p hs b)
  sameX l l' e _:=by
    have he:l=qrWholeDstOrd p hs l':=Fin.ext e
    change qrWholeX p hD (oe.symm l)=qrWholeX p hD (oe.symm (qrWholeDstOrd p hs l'))
    rw [he]
  sameY l l' b b' e e' _:=by
    have he:l=qrWholeDstOrd p hs l':=Fin.ext e
    have hb:b=qrWholeDstB p hs b':=Fin.ext e'
    change qrWholeY p (oe.symm l) b=qrWholeY p (oe.symm (qrWholeDstOrd p hs l')) (qrWholeDstB p hs b')
    rw [he,hb]
def qrWholeFree (hs:qrlsame p=true) (hm:(qrls p).marked=1) (hD:qrlNo p-qrlU p≤qrla p-qrlk p) (g:G) (b:Bpos):U:=
  ⟨g.val*((qrls p).width-1)+(b.val.val-1),by
    let w:ℕ:=(qrls p).width-1
    have ew:qrls p=qrlt p:=(qrl_shape_gates p).2.2.2.2.2.2.2 hs
    have hb:b.val.val<(qrls p).width:=by simpa [ew] using b.val.isLt
    have hp:=b.property
    have hb':b.val.val-1<w:=by dsimp [w];omega
    have hg:g.val<qrla p-qrlk p:=lt_of_lt_of_le g.isLt hD
    have h1:g.val*w+(b.val.val-1)<(g.val+1)*w:=by rw [Nat.add_mul,one_mul]; exact Nat.add_lt_add_left hb' _
    have h2:(g.val+1)*w≤(qrla p-qrlk p)*w:=Nat.mul_le_mul_right w hg
    change g.val*w+(b.val.val-1)<(qrla p-qrlk p)*((qrls p).width-(qrls p).marked)
    rw [hm]
    exact h1.trans_le h2⟩
theorem qrWholeFreeA (hs:qrlsame p=true) (hm:(qrls p).marked=1) (hD:qrlNo p-qrlU p≤qrla p-qrlk p) (g:G) (b:Bpos):qrlocalFreeA p (qrWholeFree p hs hm hD g b)=qrWholeBottom p hD g:=by
  have ew:qrls p=qrlt p:=(qrl_shape_gates p).2.2.2.2.2.2.2 hs
  have hb:b.val.val<(qrls p).width:=by simpa [ew] using b.val.isLt
  have hp:=b.property
  have hw:0<(qrls p).width-1:=by simpa [hm] using (qrl_shape_gates p).2.2.2.2.2.1
  have hb':b.val.val-1<(qrls p).width-1:=by omega
  apply Fin.ext
  change qrlk p+(g.val*((qrls p).width-1)+(b.val.val-1))/((qrls p).width-(qrls p).marked)=qrlk p+g.val
  rw [hm,Nat.mul_comm g.val ((qrls p).width-1),Nat.mul_add_div hw,Nat.div_eq_of_lt hb',add_zero]
theorem qrWholeFreeB (hs:qrlsame p=true) (hm:(qrls p).marked=1) (hD:qrlNo p-qrlU p≤qrla p-qrlk p) (g:G) (b:Bpos):(qrlocalFreeB p (qrWholeFree p hs hm hD g b)).val=b.val.val:=by
  have ew:qrls p=qrlt p:=(qrl_shape_gates p).2.2.2.2.2.2.2 hs
  have hb:b.val.val<(qrls p).width:=by simpa [ew] using b.val.isLt
  have hp:=b.property
  have hb':b.val.val-1<(qrls p).width-1:=by omega
  change (qrls p).marked+(g.val*((qrls p).width-1)+(b.val.val-1))%((qrls p).width-(qrls p).marked)=b.val.val
  rw [hm,Nat.mul_comm g.val ((qrls p).width-1),Nat.mul_add_mod,Nat.mod_eq_of_lt hb']
  omega
def qrWholeQ (hD:qrlNo p-qrlU p≤qrla p-qrlk p):Matrix G U ℂ:=fun g u=>if qrlocalFreeA p u=qrWholeBottom p hD g then 1 else 0
theorem qrWholeA0Read (hs:qrlsame p=true) (hD:qrlNo p-qrlU p≤qrla p-qrlk p) (oe:U⊕G≃N) (r:U⊕G) (u:U):
    qrGroupFree2039 (qrWholeQ p hD) r u=qrlocalA p (qrWholeFactors p hs hD oe) (oe r) u:=by
  classical
  rcases r with v|g
  · by_cases e:v=u
    · subst v; simp [qrGroupFree2039,qrlocalA,qrWholeFactors,qrWholeX,qrWholeY]
    · by_cases ea:qrlocalFreeA p u=qrlocalFreeA p v
      · have eb:qrlocalFreeB p u≠qrlocalFreeB p v:=fun he=>e ((qrLocalFree_inj2039 p (Prod.ext ea he)).symm)
        simp [qrGroupFree2039,qrlocalA,qrWholeFactors,qrWholeX,qrWholeY,e,ea,eb]
      · simp [qrGroupFree2039,qrlocalA,qrWholeFactors,qrWholeX,qrWholeY,e,ea]
  · simp [qrGroupFree2039,qrWholeQ,qrlocalA,qrWholeFactors,qrWholeX,qrWholeY]
#print axioms qrWholeFreeA
#print axioms qrWholeFreeB
#print axioms qrWholeA0Read
end
end RectangularH3.FAOriginalQR2039
