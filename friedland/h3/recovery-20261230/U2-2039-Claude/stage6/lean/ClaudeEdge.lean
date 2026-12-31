import Axis1063
import Bridge1084
import All1085
import StarGrid1104
import MultiGrid1110
/-! The four model suppliers on the boundary diagonal d = b-a+2.
The proofs are copied verbatim from Axis1063, Cluster1083, StarGlobal1103,
MultiGlobal1109, All1085, StarGrid1104, MultiGrid1110; the only change is the
hypothesis `small : d+a ≤ b+2` in place of `d < b-a+2`.  It is used only to get
`H+1 ≤ b` for `H = d+(a-3)` (owner47/1083/1103/1109 need exactly `H+1 ≤ b`). -/
open RectangularH3 RectangularH3.Gale RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
namespace RectangularH3.U2Sector40
open Module
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 150000

theorem precut1063e {a b r d E n:ℕ} {I J:Type} [Fintype I] [Fintype J]
    (a5:4≤a) (dp:2≤d) (small:d+a≤b+2)
    (eq:E=L a b+d) (total:r+E=a*b)
    (width:n≤b) (label:Fin n↪Fin r) (rep:I→Fin n) :
    ∃T:Fin n→Submodule ℂ (Fin E→ℂ),
    (∀ S:Finset (Fin n),finrank ℂ ↑(S.sup T)=min (S.card*(d+(a-3))) E) ∧
    ∀ (W:Fin n→Submodule ℂ (Fin E→ℂ)) (G:J→I→ℂ),
    (∀i,W i≤T i)→(∀i,finrank ℂ (W i)=d)→
    (∀Y:I→Fin E→ℂ,(∀i,Y i∈W (rep i))→(∀a,(∑i,G a i • Y i)=0)→∀i,Y i=0)→
    ∃ x:Fin r→Fin a→ℂ,∃ y:Fin r→Fin b→ℂ,
      GaleDirect (fun i=>label (rep i)) G x y := by
  classical
  obtain ⟨B,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : b≠0)
  let u:=a-3
  let H:=d+u
  have ax:a=3+u:=by dsimp [u];omega
  have hf:4≤H+1:=by dsimp [H,u];omega
  have fb:H+1≤B+1:=by dsimp [H,u];omega
  have hde:E=a+(B+1)-2+d:=eq
  have ecard:E=(B+1)+(H+1):=by dsimp only [H,u];omega
  have sum:B+1+u*B+u+((B+1)-(H+1))+E=a*(B+1):=by
    have sub:(B+1)-(H+1)+(H+1)=B+1:=Nat.sub_add_cancel fb
    calc _ = ((B+1)-(H+1)+(H+1))+(B+1)+(B+1)+u*(B+1) := by rw [ecard];ring
         _ = a*(B+1) := by rw [sub,ax];ring
  have room:B+1+u*B+u+((B+1)-(H+1))≤r:=(Nat.add_right_cancel (sum.trans total.symm)).le
  have cP:Fintype.card (Unit⊕Fin H)≤Fintype.card (Fin (B+1)):=by
    simp only [Fintype.card_sum,Fintype.card_unit,Fintype.card_fin];omega
  obtain ⟨p⟩:=Function.Embedding.nonempty_of_card_le cP
  let o:Fin E≃M2OwnerOut6592135 (B+1) H:=Fintype.equivOfCardEq (by
    simp only [M2OwnerOut6592135,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin];omega)
  obtain ⟨v,hv,_,vn⟩:=m2_positive_square_nodes6592135 (B+1)
  let e:=Fin.castLEEmb width
  obtain ⟨ω,hp,uniform⟩:=owner47 hf fb ecard e v hv vn p o
  refine ⟨_,uniform,?_⟩
  intro W G inside dim direct
  have key:=actual47 (d:=d) (u:=u) rfl e rep v hv p o room label ω hp
    (fun i j=>G j i) W inside dim direct
  rwa [←ax] at key

theorem precut1083e {a b r d E n m:ℕ} {I J:Type} [Fintype I] [Fintype J]
    (a4:4≤a) (dp:2≤d) (small:d+a≤b+2)
    (eq:E=L a b+d) (total:r+E=a*b)
    (width:n≤b) (label:Fin n↪Fin r) (rep:I→Fin n)
    (lo:m*(d+(a-3))<E) (hi:E≤m*(d+(a-3)+1)) :
    ∃T:Fin n→Submodule ℂ (Fin E→ℂ),
    (∀ S:Finset (Fin n),finrank ℂ ↑(S.sup T)=min (S.card*(d+(a-3))) E) ∧
    (∀q:ℕ,0<q→∃g:Fin q→Fin n→ℂ,∀S:Finset (Fin n),S.Nonempty→min (q*E) (S.card*d+min S.card (q+1))≤
      finrank ℂ ↑(S.sup (fun i=>(T i).map (spread1016 g i)))) ∧
    ∀ (W:Fin n→Submodule ℂ (Fin E→ℂ)) (G:J→I→ℂ),
    (∀i,W i≤T i)→(∀i,finrank ℂ (W i)=d)→
    (∀Y:I→Fin E→ℂ,(∀i,Y i∈W (rep i))→(∀a,(∑i,G a i • Y i)=0)→∀i,Y i=0)→
    ∃ x:Fin r→Fin a→ℂ,∃ y:Fin r→Fin b→ℂ,
      GaleDirect (fun i=>label (rep i)) G x y := by
  classical
  obtain ⟨B,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : b≠0)
  let u:=a-3
  let H:=d+u
  have ax:a=3+u:=by dsimp [u];omega
  have hf:4≤H+1:=by dsimp [H,u];omega
  have fb:H+1≤B+1:=by dsimp [H,u];omega
  have hde:E=a+(B+1)-2+d:=eq
  have ecard:E=(B+1)+(H+1):=by dsimp only [H,u];omega
  have sum:B+1+u*B+u+((B+1)-(H+1))+E=a*(B+1):=by
    have sub:(B+1)-(H+1)+(H+1)=B+1:=Nat.sub_add_cancel fb
    calc _ = ((B+1)-(H+1)+(H+1))+(B+1)+(B+1)+u*(B+1) := by rw [ecard];ring
         _ = a*(B+1) := by rw [sub,ax];ring
  have room:B+1+u*B+u+((B+1)-(H+1))≤r:=(Nat.add_right_cancel (sum.trans total.symm)).le
  have cP:Fintype.card (Unit⊕Fin H)≤Fintype.card (Fin (B+1)):=by
    simp only [Fintype.card_sum,Fintype.card_unit,Fintype.card_fin];omega
  obtain ⟨p⟩:=Function.Embedding.nonempty_of_card_le cP
  let o:Fin E≃M2OwnerOut6592135 (B+1) H:=Fintype.equivOfCardEq (by
    simp only [M2OwnerOut6592135,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin];omega)
  obtain ⟨v,hv,_,vn⟩:=m2_positive_square_nodes6592135 (B+1)
  let e:=Fin.castLEEmb width
  obtain ⟨ω,hp,uniform,weights⟩:=owner1083 e hf fb ecard (show 1≤u by dsimp [u];omega)
    (show H=d+u by rfl) lo hi v hv vn p o
  refine ⟨_,uniform,weights,?_⟩
  intro W G inside dim direct
  have key:=actual47 (d:=d) (u:=u) rfl e rep v hv p o room label ω hp
    (fun i j=>G j i) W inside dim direct
  rwa [←ax] at key

theorem precut1103e {a b r d E n m R:ℕ} {I J:Type} [Fintype I] [Fintype J]
    (a4:4≤a) (dp:2≤d) (small:d+a≤b+2)
    (eq:E=L a b+d) (total:r+E=a*b)
    (width:n≤b) (label:Fin n↪Fin r) (rep:I→Fin n)
    (lo:m*(d+(a-3))<E) (hm:2≤m) (rp:0<R)
    (rs:(m*R+1)*d+R≤R*E) (block:Block1103 b (d+(a-3)) E m R) :
    ∃T:Fin n→Submodule ℂ (Fin E→ℂ),
    (∀ S:Finset (Fin n),finrank ℂ ↑(S.sup T)=min (S.card*(d+(a-3))) E) ∧
    (∀q:ℕ,0<q→∃g:Fin q→Fin n→ℂ,∀S:Finset (Fin n),S.Nonempty→min (q*E) (S.card*d+min S.card (q+1))≤
      finrank ℂ ↑(S.sup (fun i=>(T i).map (spread1016 g i)))) ∧
    ∀ (W:Fin n→Submodule ℂ (Fin E→ℂ)) (G:J→I→ℂ),
    (∀i,W i≤T i)→(∀i,finrank ℂ (W i)=d)→
    (∀Y:I→Fin E→ℂ,(∀i,Y i∈W (rep i))→(∀a,(∑i,G a i • Y i)=0)→∀i,Y i=0)→
    ∃ x:Fin r→Fin a→ℂ,∃ y:Fin r→Fin b→ℂ,
      GaleDirect (fun i=>label (rep i)) G x y := by
  classical
  obtain ⟨B,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : b≠0)
  let u:=a-3
  let H:=d+u
  have ax:a=3+u:=by dsimp [u];omega
  have hf:4≤H+1:=by dsimp [H,u];omega
  have fb:H+1≤B+1:=by dsimp [H,u];omega
  have hde:E=a+(B+1)-2+d:=eq
  have ecard:E=(B+1)+(H+1):=by dsimp only [H,u];omega
  have sum:B+1+u*B+u+((B+1)-(H+1))+E=a*(B+1):=by
    have sub:(B+1)-(H+1)+(H+1)=B+1:=Nat.sub_add_cancel fb
    calc _ = ((B+1)-(H+1)+(H+1))+(B+1)+(B+1)+u*(B+1) := by rw [ecard];ring
         _ = a*(B+1) := by rw [sub,ax];ring
  have room:B+1+u*B+u+((B+1)-(H+1))≤r:=(Nat.add_right_cancel (sum.trans total.symm)).le
  have cP:Fintype.card (Unit⊕Fin H)≤Fintype.card (Fin (B+1)):=by
    simp only [Fintype.card_sum,Fintype.card_unit,Fintype.card_fin];omega
  obtain ⟨p⟩:=Function.Embedding.nonempty_of_card_le cP
  let o:Fin E≃M2OwnerOut6592135 (B+1) H:=Fintype.equivOfCardEq (by
    simp only [M2OwnerOut6592135,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin];omega)
  obtain ⟨v,hv,_,vn⟩:=m2_positive_square_nodes6592135 (B+1)
  let e:=Fin.castLEEmb width
  obtain ⟨ω,hp,uniform,weights⟩:=owner1103 e hf fb ecard (show 1≤u by dsimp [u];omega)
    (show H=d+u by rfl) lo hm rp rs block v hv vn p o
  refine ⟨_,uniform,weights,?_⟩
  intro W G inside dim direct
  have key:=actual47 (d:=d) (u:=u) rfl e rep v hv p o room label ω hp
    (fun i j=>G j i) W inside dim direct
  rwa [←ax] at key

theorem precut1109e {a b r d E n m R:ℕ} {I J:Type} [Fintype I] [Fintype J]
    (a4:4≤a) (dp:2≤d) (small:d+a≤b+2)
    (eq:E=L a b+d) (total:r+E=a*b)
    (width:n≤b) (label:Fin n↪Fin r) (rep:I→Fin n)
    (lo:m*(d+(a-3))<E) (hm:2≤m) (rp:0<R)
    (slack:m*d+2≤E)
    (space:∀t:ℕ,t≤R→t*E≤(m*t+(m-1))*(d+(a-3))) (rs:(m*R+(m-1))*d+R≤R*E)
    (block:Block1109 b (d+(a-3)) E m R) :
    ∃T:Fin n→Submodule ℂ (Fin E→ℂ),
    (∀ S:Finset (Fin n),finrank ℂ ↑(S.sup T)=min (S.card*(d+(a-3))) E) ∧
    (∀q:ℕ,0<q→∃g:Fin q→Fin n→ℂ,∀S:Finset (Fin n),S.Nonempty→min (q*E) (S.card*d+min S.card (q+1))≤
      finrank ℂ ↑(S.sup (fun i=>(T i).map (spread1016 g i)))) ∧
    ∀ (W:Fin n→Submodule ℂ (Fin E→ℂ)) (G:J→I→ℂ),
    (∀i,W i≤T i)→(∀i,finrank ℂ (W i)=d)→
    (∀Y:I→Fin E→ℂ,(∀i,Y i∈W (rep i))→(∀a,(∑i,G a i • Y i)=0)→∀i,Y i=0)→
    ∃ x:Fin r→Fin a→ℂ,∃ y:Fin r→Fin b→ℂ,
      GaleDirect (fun i=>label (rep i)) G x y := by
  classical
  obtain ⟨B,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : b≠0)
  let u:=a-3
  let H:=d+u
  have ax:a=3+u:=by dsimp [u];omega
  have hf:4≤H+1:=by dsimp [H,u];omega
  have fb:H+1≤B+1:=by dsimp [H,u];omega
  have hde:E=a+(B+1)-2+d:=eq
  have ecard:E=(B+1)+(H+1):=by dsimp only [H,u];omega
  have sum:B+1+u*B+u+((B+1)-(H+1))+E=a*(B+1):=by
    have sub:(B+1)-(H+1)+(H+1)=B+1:=Nat.sub_add_cancel fb
    calc _ = ((B+1)-(H+1)+(H+1))+(B+1)+(B+1)+u*(B+1) := by rw [ecard];ring
         _ = a*(B+1) := by rw [sub,ax];ring
  have room:B+1+u*B+u+((B+1)-(H+1))≤r:=(Nat.add_right_cancel (sum.trans total.symm)).le
  have cP:Fintype.card (Unit⊕Fin H)≤Fintype.card (Fin (B+1)):=by
    simp only [Fintype.card_sum,Fintype.card_unit,Fintype.card_fin];omega
  obtain ⟨p⟩:=Function.Embedding.nonempty_of_card_le cP
  let o:Fin E≃M2OwnerOut6592135 (B+1) H:=Fintype.equivOfCardEq (by
    simp only [M2OwnerOut6592135,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin];omega)
  obtain ⟨v,hv,_,vn⟩:=m2_positive_square_nodes6592135 (B+1)
  let e:=Fin.castLEEmb width
  obtain ⟨ω,hp,uniform,weights⟩:=owner1109 e hf fb ecard (show 1≤u by dsimp [u];omega)
    (show H=d+u by rfl) lo hm rp slack space rs block v hv vn p o
  refine ⟨_,uniform,weights,?_⟩
  intro W G inside dim direct
  have key:=actual47 (d:=d) (u:=u) rfl e rep v hv p o room label ω hp
    (fun i j=>G j i) W inside dim direct
  rwa [←ax] at key

theorem model1063e {a b c d E m w:ℕ} (st:Strict a b c) (a4:4≤a)
    (eq:deficit a b c=L a b+d) (e:deficit a b c=E) (hd:2≤d) (small:d+a≤b+2)
    (lo:m*d+w≤E) (hi:E≤m*(d+(a-3))) (wu:w≤a-3) :
    Model1063 a b (expected a b c) d E w := by
  have total:expected a b c+E=a*b:=by rw [←e];exact (m2_true_ceil_pays_712_1011 st).1
  intro n I J _ _ width label rep
  obtain ⟨T,rank,carry⟩:=precut1063e (J:=J) a4 hd small (e.symm.trans eq) total width label rep
  exact ⟨T,rank,fun q hq=>bundle1039 hq (by omega) hi lo T rank,carry⟩

theorem owner1085e {a b c d E m:ℕ} (st:Strict a b c)
    (eq:deficit a b c=L a b+d) (e:deficit a b c=E) (hd:2≤d) (small:d+a≤b+2)
    (lo:m*(d+(a-3))<E) (hi:E≤m*(d+(a-3)+1)) :
    Model1084 a b (expected a b c) d E := by
  have a4:4≤a:=by cases st;omega
  have total:expected a b c+E=a*b:=by rw [←e];exact (m2_true_ceil_pays_712_1011 st).1
  intro n I J _ _ width label rep
  exact precut1083e (J:=J) a4 hd small (e.symm.trans eq) total width label rep lo hi


theorem starModel1104e {a b c d R:ℕ} (st:Strict a b c)
    (eq:deficit a b c=L a b+d) (hd:2≤d) (small:d+a≤b+2)
    (hm:2≤deficit a b c/d) (lo:(a-2)*(deficit a b c/d)<deficit a b c%d)
    (rp:0<R) (ht:R*(deficit a b c%d-(deficit a b c/d)*(a-3))≤d+(a-3))
    (rs:d≤R*(deficit a b c%d-1)) :
    Model1084 a b (expected a b c) d (deficit a b c) := by
  let E:=deficit a b c
  let m:=E/d
  let s:=E%d
  let H:=d+(a-3)
  let t:=s-m*(a-3)
  change 2≤m at hm
  change (a-2)*m<s at lo
  change R*t≤H at ht
  have a4:4≤a:=by cases st;omega
  have em:m*d+s=E:=by rw [Nat.mul_comm];exact Nat.div_add_mod E d
  have mt:m*(a-3)+m<s:=by
    rw [←Nat.mul_succ,show (a-3).succ=a-2 by omega,Nat.mul_comm]
    exact lo
  have he:E=m*H+t:=by
    unfold H t
    rw [Nat.mul_add, Nat.add_assoc, Nat.add_sub_of_le (show m*(a-3)≤s by omega)]
    exact em.symm
  have tp:m<t:=by unfold t;omega
  have hl:m*H<E:=lt_of_lt_of_eq (Nat.lt_add_of_pos_right (show 0<t by omega)) he.symm
  have hb:H<b:=by unfold H;omega
  have block:Block1103 b H E m R:=by
    intro n q _ qr z v hv vn o J size
    exact starUnion1102 (H:=H) (δ:=t) (m:=m) z J size hm (by unfold H;omega) tp.le
      ((Nat.mul_le_mul_right t qr).trans ht) hb he v hv vn o
  have bill:(m*R+1)*d+R≤R*E:=by
    have t1:R*(s-1)+R=R*s:=by rw [←Nat.mul_succ,show (s-1).succ=s by omega]
    change d≤R*(s-1) at rs
    linarith only [t1,rs,congrArg (R*·) em]
  have total:expected a b c+E=a*b:=(m2_true_ceil_pays_712_1011 st).1
  intro n I J _ _ width label rep
  exact precut1103e (J:=J) a4 hd small eq total width label rep hl hm rp bill block


theorem multiModel1110e {a b c d:ℕ} (st:Strict a b c)
    (eq:deficit a b c=L a b+d) (hd:2≤d) (small:d+a≤b+2)
    (hm:3≤deficit a b c/d) (lo:(a-2)*(deficit a b c/d)<deficit a b c%d)
    (cap:deficit a b c%d≤(deficit a b c/d-2)*(deficit a b c/d)) :
    Model1084 a b (expected a b c) d (deficit a b c) := by
  let E:=deficit a b c
  let m:=E/d
  let s:=E%d
  let H:=d+(a-3)
  let t:=s-m*(a-3)
  change 3≤m at hm
  change (a-2)*m<s at lo
  change s≤(m-2)*m at cap
  have a4:4≤a:=by cases st;omega
  have em:m*d+s=E:=by rw [Nat.mul_comm];exact Nat.div_add_mod E d
  have mt:m*(a-3)+m<s:=by
    rw [←Nat.mul_succ,show (a-3).succ=a-2 by omega,Nat.mul_comm]
    exact lo
  have he:E=m*H+t:=by
    unfold H t
    rw [Nat.mul_add, Nat.add_assoc, Nat.add_sub_of_le (show m*(a-3)≤s by omega)]
    exact em.symm
  have tp:m<t:=by unfold t;omega
  have hl:m*H<E:=lt_of_lt_of_eq (Nat.lt_add_of_pos_right (show 0<t by omega)) he.symm
  have orig:E=b+(H+1):=by change E=L a b+d at eq; unfold L at eq;unfold H;omega
  obtain ⟨R,rp,width,upper,rs,_⟩:=multiArith1107 (show 1≤a-3 by omega) hm
    (show H=d+(a-3) from rfl) orig em mt cap (Nat.mod_lt E (by omega:0<d))
  change R*t+(m-1)≤b at width
  change R*t≤(m-1)*H at upper
  have block:Block1109 b H E m R:=by
    intro n q _ qr z v hv vn o J size
    let r:=J.card-m*q
    have count:J.card=m*q+r:=by unfold r;omega
    have enough:q*t+r≤b:=by
      have h:=Nat.mul_le_mul_right t qr
      omega
    obtain ⟨ω,G,rk⟩:=multiUnion1108 (H:=H) (δ:=t) (m:=m) z J count (by omega)
      (by unfold H;omega) tp.le enough he v hv vn o
    have e1:q*E=q*(m*H)+q*t:=by rw [he,Nat.mul_add]
    have e2:J.card*H=q*(m*H)+r*H:=by rw [count,Nat.add_mul];ring
    refine ⟨ω,G,le_trans ?_ rk⟩
    omega
  have bill:(m*R+(m-1))*d+R≤R*E:=by
    rw [Nat.add_mul,show m*R*d=R*(m*d) by ring, Nat.add_assoc]
    exact (Nat.add_le_add_left rs _).trans_eq (by rw [←Nat.mul_add,em])
  have space(q:ℕ)(qr:q≤R):q*E≤(m*q+(m-1))*H:=by
    rw [he,Nat.mul_add,Nat.add_mul,show m*q*H=q*(m*H) by ring]
    exact Nat.add_le_add_left ((Nat.mul_le_mul_right t qr).trans upper) _
  have total:expected a b c+E=a*b:=(m2_true_ceil_pays_712_1011 st).1
  intro n I J _ _ labelWidth label rep
  exact precut1109e (J:=J) a4 hd small eq total labelWidth label rep hl (show 2≤m by omega) rp
    (show m*d+2≤E by omega) space bill block

#print axioms model1063e
#print axioms owner1085e
#print axioms starModel1104e
#print axioms multiModel1110e
end RectangularH3.U2Sector40
