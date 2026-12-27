import U5V24AuthenticAbbreviationAttributesFor562OriginalValuesDec27
namespace RectangularH3.Backwards107.YearEnd.Seats100
open RectangularH3.Packet RectangularH3.PaperPencil RectangularH3.EarlyTransport46 Matrix MvPolynomial
open scoped BigOperators Classical
noncomputable section
local instance (p : List ℕ) : Fintype (PacketLabelsDec25 p) := by unfold PacketLabelsDec25;infer_instance
local instance (p q : List ℕ) : Fintype (TinyReceiverPacketSite1225 p q) := by unfold TinyReceiverPacketSite1225;infer_instance
set_option maxHeartbeats 2000000
theorem packets
 {a b t:ℕ} (ha:13≤a) (wide:100≤b)(hfit:u5OriginalRealTwoPacketSeatsDec26 a b t) (tiny:U5PositiveLowPhysicalCoreDec26 a b t) :
 let c:=L a b+t
 let R:=expected a b c
 let M:=balancedOwner100 a R
 let d:=thirdDegree100 a b R
 let N:=finRotate a
 let ell:=fun g=>c-b-d (N.symm g)
 let sig:=R*(L a b+c)-a*b*c
 ∃ A B:Fin a→ℕ,
   (∀i,A i+B i=nativeSupplyU6 a b R i) ∧
   (∀i,A i+B (N.symm i)=nativeZtoTwoU6 a b c R sig i) ∧
   ∀i,∃ P Q:List ℕ,∃ z:ℕ,
   (P++Q).sum+(2*d i+1)=M i ∧
   (∀u∈P++Q,d i+1≤u ∧ u≤2*d i+1) ∧
   2*d i+1≤ell (N (N i)) ∧ 2*d i+1≤ell (N (N (N i))) ∧
   z≤d i*(2*d i+1) ∧ A i=d i*P.sum+z ∧ B i=d i*Q.sum+(d i*(2*d i+1)-z) := by
 let c:=L a b+t
 let R:=expected a b c
 let m:=R/a
 let D:=2*m-b
 let M:=balancedOwner100 a R
 let d:=thirdDegree100 a b R
 let N:=finRotate a
 let ell:=fun g=>c-b-d (N.symm g)
 let sig:=R*(L a b+c)-a*b*c
 dsimp only
 unfold U5PositiveLowPhysicalCoreDec26 at tiny
 dsimp only at tiny
 rcases tiny with ⟨D3,D14,⟨A,B,flowS,flowZ⟩,_⟩
 change 0<D at D3
 change D<14 at D14

 have ap:0<a:=by omega
 have Ddef:D=2*m-b:=rfl
 have own(i:Fin a):m≤M i ∧ M i≤m+1:=balanced_owner_bounds100 ap i
 have bounds(i:Fin a):D≤d i ∧ d i≤D+2:=by
   have a1:=own i
   have a2:=own (N i)
   change D≤M i+M (N i)-b ∧ M i+M (N i)-b≤D+2
   omega
 have bw:100≤b:=wide
 have fit(i:Fin a):2*d i+1≤ell (N (N i)) ∧ 2*d i+1≤ell (N (N (N i))):=hfit i
 refine ⟨A,B,flowS,flowZ,?_⟩
 intro i
 have hd:0<d i:=by have:=bounds i;omega
 have hm:3*d i+2≤M i:=by have:=own i;have:=bounds i;omega
 have mass:A i+B i=d i*M i:=by
   have h:=flowS i
   change A i+B i=M i*d i at h
   exact h.trans (Nat.mul_comm _ _)
 obtain ⟨P,Q,z,sz,br,cap,hA,hB⟩:=
   original_special_packet_two_destination_plan_dec25 hd hm (fit i).1 (fit i).2 mass
 exact ⟨P,Q,z,sz,br,(fit i).1,(fit i).2,cap,hA,hB⟩

#print axioms packets
theorem realSize
 {a b t:ℕ}(ha:13≤a)(wide:100≤b)(_hfit:u5OriginalRealTwoPacketSeatsDec26 a b t)(tiny:U5PositiveLowPhysicalCoreDec26 a b t)(g:Fin a):
 let c:=L a b+t;let r:=expected a b c;let M:=balancedOwner100 a r
 let dp:=thirdDegree100 a b r ((finRotate a).symm g)
 let s:=M g+M ((finRotate a).symm g)
 (∀i,M i≤b) ∧ (∀i,b-M g≤M i) ∧ s=b+dp ∧ s≤c ∧ c-s=c-b-dp ∧
 ∀both:(Fin (M g)⊕Fin (M ((finRotate a).symm g)))↪Fin r,
 let fixed:Fin s↪Fin r:=finSumFinEquiv.symm.toEmbedding.trans both
 ∃Z0:Matrix (Fin r) (Fin c) ℂ,∃Q:Matrix (Fin c) (Fin (c-s)) ℂ,
 QuotientSplit (labels Z0 fixed) Q ∧
 ∀Z:Matrix (Fin r) (Fin c) ℂ,(∀z,Z (both z)=Z0 (both z))→
 Function.Surjective (labels Z fixed).mulVec ∧ QuotientSplit (labels Z fixed) Q:=by
 classical
 dsimp only
 let c:=L a b+t
 let r:=expected a b c
 let m:=r/a
 let M:=balancedOwner100 a r
 let old:=(finRotate a).symm g
 let s:=M g+M old
 let dp:=thirdDegree100 a b r old
 have ap:0<a:=by omega
 have lo:0<2*m-b:=tiny.1
 have hi:2*m-b<14:=tiny.2.1
 have lower(i:Fin a):m≤M i:=(balanced_owner_bounds100 ap i).1
 have upper(i:Fin a):M i≤m+1:=(balanced_owner_bounds100 ap i).2
 have bmin:100≤b:=wide
 have mb(i:Fin a):M i≤b:=by have:=upper i;omega
 have mk(i:Fin a):b-M g≤M i:=by have:=lower i;have:=lower g;omega
 have deg:dp=M old+M g-b:=by
   change M old+M ((finRotate a) ((finRotate a).symm g))-b=M old+M g-b
   rw[Equiv.apply_symm_apply]
 have size:s=b+dp:=by dsimp[s];rw[deg];have:=lower old;have:=lower g;omega
 have budget: a≤c-b-dp:=by
   obtain ⟨_,_,_,pay⟩:=tiny
   exact (pay g g).2.1.1
 have fits:s≤c:=by omega
 have equal:c-s=c-b-dp:=by omega
 refine ⟨mb,mk,size,fits,equal,?_⟩
 intro both
 let fixed:Fin s↪Fin r:=finSumFinEquiv.symm.toEmbedding.trans both
 obtain ⟨Z0,Q,_,_,split,preserve⟩:=original_receiver_third_quotient_survives_all_outside_placements1225
   fixed fits (0:Matrix (Fin r) (Fin c) ℂ)
 exact ⟨Z0,Q,split,fun Z h=>preserve Z (fun j=>h (finSumFinEquiv.symm j))⟩

#print axioms realSize
theorem places
 {a b t:ℕ}(ha:13≤a)(wide:100≤b)(hfit:u5OriginalRealTwoPacketSeatsDec26 a b t)(tiny:U5PositiveLowPhysicalCoreDec26 a b t)(g:Fin a):
 let c:=L a b+t;let r:=expected a b c;let P:=(finRotate a).symm
 let M:=balancedOwner100 a r;let s:=M g+M (P g);let e:=c-s;let k:=b-M g
 let sig:=r*(L a b+c)-a*b*c
 ∀A B:Fin a→ℕ,(∀i,A i+B (P i)=nativeZtoTwoU6 a b c r sig i) →
 ∀both:(Fin (M g)⊕Fin (M (P g)))↪Fin r,let fixed:Fin s↪Fin r:=finSumFinEquiv.symm.toEmbedding.trans both
 let O:={z:Fin r // z∉Set.range both}
 ∀n:ℕ,∀p:Fin n→ℕ,let R:=Σi,Fin (p i)
 let Don:=Fin (M (P (P g)))⊕Fin (M (P (P (P g))))
 ∀don:Don↪O,∀sel:R↪Don,let pin:=sel.trans don
 ∀_pos:∀i,Fin (p i)↪Fin e,∀arms:∀i,Fin (p i)→ℕ,
 (∀i j,arms i j≤15)→(∑i,∑j,arms i j)=A (P (P g))+B (P (P (P g)))→
 ∃Q:Matrix (Fin c) (Fin e) ℂ,∃sl:∀i,Fin (p i)↪Fin e,
 let load:=fun u=>∑i,∑j,if sl i j=u then 1+arms i j else 0
 (∀u,load u≤k) ∧
 ∃fill:(Σu:Fin e,Fin (k-load u))↪{x:O//x∉Set.range pin},
 ∃Z:Matrix (Fin r) (Fin c) ℂ,QuotientSplit (labels Z fixed) Q ∧
 (∀j:R,vecMul (Z (pin j).val) Q=(1:Matrix (Fin e) (Fin e) ℂ) (sl j.1 j.2)) ∧
 (∀j,vecMul (Z (fill j).val.val) Q=(1:Matrix (Fin e) (Fin e) ℂ) j.1):=by
 classical
 dsimp only
 intro A B flow both n p don sel pos arms cap amount
 obtain ⟨_,_,_,_,dim,third⟩:=realSize ha wide hfit tiny g
 obtain ⟨Z0,Q,split,keep⟩:=third both
 have pay:=tiny193_physical_original_arm_plan_fills_the_true_receiver1225_actualtwo_dec26_unwindowed_positive ha tiny g A B flow both n p don sel
 dsimp only at pay
 rw[←dim] at pay
 obtain ⟨sl,room,fill,Z,hp,hf,hk⟩:=pay pos arms cap amount Q split.lifted Z0
 exact ⟨Q,sl,room,fill,Z,(keep Z hk).2,hp,hf⟩

#print axioms places
theorem singleSplit
 {a b t:ℕ}(ha:13≤a)(wide:100≤b)(hfit:u5OriginalRealTwoPacketSeatsDec26 a b t)(tiny:U5PositiveLowPhysicalCoreDec26 a b t):
 let c:=L a b+t;let r:=expected a b c;let M:=balancedOwner100 a r
 let d:=thirdDegree100 a b r;let N:=finRotate a;let ell:=fun g=>c-b-d (N.symm g)
 let sig:=r*(L a b+c)-a*b*c
 ∃A B:Fin a→ℕ,∃P Q:Fin a→List ℕ,∃side:∀i,Fin (d i)⊕Fin (d i)→Bool,
 (∀i,A i+B i=nativeSupplyU6 a b r i) ∧
 (∀i,A i+B (N.symm i)=nativeZtoTwoU6 a b c r sig i) ∧
 ∀i, (P i++Q i).sum+(2*d i+1)=M i ∧
   (∀w∈P i++Q i,d i+1≤w ∧ w≤2*d i+1) ∧
   2*d i+1≤ell (N (N i)) ∧ 2*d i+1≤ell (N (N (N i))) ∧
   d i≤15 ∧ b-M (N i)+d i=M i ∧
   (∑_:PacketLabelsDec25 (P i),d i)+(∑j,actualSingleSplitPerMarkArms1225 (side i) j)=A i ∧
   (∑_:PacketLabelsDec25 (Q i),d i)+(∑j,actualSingleSplitPerMarkArms1225 (fun j=>!(side i j)) j)=B i :=by
 classical
 dsimp only
 let c:=L a b+t
 let r:=expected a b c
 let M:=balancedOwner100 a r
 let d:=thirdDegree100 a b r
 let N:=finRotate a
 let m:=r/a
 have ap:0<a:=by omega
 have small:2*m-b<14:=tiny.2.1
 have lo:0<2*m-b:=tiny.1
 have bw:100≤b:=wide
 obtain ⟨A,B,hS,hZ,plan⟩:=packets ha wide hfit tiny
 choose P Q z mass fit capA capB zcap hA hB using plan
 choose side paidA paidB _ _ using fun i=>
   actual_donor_two_per_mark_quotas_are_one_original_split1225 (P i) (Q i) (zcap i) (hA i) (hB i)
 refine ⟨A,B,P,Q,side,hS,hZ,?_⟩
 intro i
 have hm:m≤M i ∧ M i≤m+1:=balanced_owner_bounds100 ap i
 have hf:m≤M (N i) ∧ M (N i)≤m+1:=balanced_owner_bounds100 ap (N i)
 have eq:d i=M i+M (N i)-b:=rfl
 refine ⟨mass i,fit i,capA i,capB i,?_,?_,paidA i,paidB i⟩
 · change d i≤15
   omega
 · change b-M (N i)+d i=M i
   omega

#print axioms singleSplit
end
end RectangularH3.Backwards107.YearEnd.Seats100
