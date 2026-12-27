import U5Original25CacheLowDegreePhaseAndPhysicalFrameOnActual395Dec27
namespace RectangularH3.Backwards107.YearEnd.Two28
open RectangularH3.Packet RectangularH3.PaperPencil RectangularH3.EarlyTransport46 Matrix MvPolynomial
open scoped BigOperators Classical
noncomputable section
local instance (p : List ℕ) : Fintype (PacketLabelsDec25 p) := by unfold PacketLabelsDec25;infer_instance
local instance (p q : List ℕ) : Fintype (TinyReceiverPacketSite1225 p q) := by unfold TinyReceiverPacketSite1225;infer_instance
set_option maxHeartbeats 2000000
/-- Two actual donors only. Reserve their complete label sets. The cost
is proportional to the actual quotient depth at the receiving slot. -/
def Core (a b t : ℕ) : Prop :=
 let c:=L a b+t
 let r:=expected a b c
 let m:=r/a
 let D:=2*m-b
 let M:=balancedOwner100 a r
 let d:=thirdDegree100 a b r
 let P:=(finRotate a).symm
 let sig:=r*(L a b+c)-a*b*c
 0<D ∧ D<14 ∧
 (∃ A B:Fin a→ℕ, (∀i,A i+B i=nativeSupplyU6 a b r i) ∧
    ∀i,A i+B (P i)=nativeZtoTwoU6 a b c r sig i) ∧
 ∀g, let e:=c-b-d (P g)
     let cells:=r-b-d (P g)
     3*d g+2≤M g ∧ 1≤e ∧ cells≤(b-M g)*e ∧
     2*(m+1)+(e-1)*15+balancedOwner100 a sig g≤cells

theorem packets
 {a b t:ℕ} (ha:13≤a) (wide:65≤b)(hfit:u5OriginalRealTwoPacketSeatsDec26 a b t) (tiny:Core a b t) :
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
 unfold Core at tiny
 dsimp only at tiny
 rcases tiny with ⟨D3,D14,⟨A,B,flowS,flowZ⟩,pay⟩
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
 have bw:65≤b:=wide
 have fit(i:Fin a):2*d i+1≤ell (N (N i)) ∧ 2*d i+1≤ell (N (N (N i))):=hfit i
 refine ⟨A,B,flowS,flowZ,?_⟩
 intro i
 have hd:0<d i:=by have:=bounds i;omega
 have hm:3*d i+2≤M i:=(pay i).1
 have mass:A i+B i=d i*M i:=by
   have h:=flowS i
   change A i+B i=M i*d i at h
   exact h.trans (Nat.mul_comm _ _)
 obtain ⟨P,Q,z,sz,br,cap,hA,hB⟩:=
   original_special_packet_two_destination_plan_dec25 hd hm (fit i).1 (fit i).2 mass
 exact ⟨P,Q,z,sz,br,(fit i).1,(fit i).2,cap,hA,hB⟩

#print axioms packets
theorem realSize
 {a b t:ℕ}(ha:13≤a)(wide:65≤b)(_hfit:u5OriginalRealTwoPacketSeatsDec26 a b t)(tiny:Core a b t)(g:Fin a):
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
 have bmin:65≤b:=wide
 have mb(i:Fin a):M i≤b:=by have:=upper i;omega
 have mk(i:Fin a):b-M g≤M i:=by have:=lower i;have:=lower g;omega
 have deg:dp=M old+M g-b:=by
   change M old+M ((finRotate a) ((finRotate a).symm g))-b=M old+M g-b
   rw[Equiv.apply_symm_apply]
 have size:s=b+dp:=by dsimp[s];rw[deg];have:=lower old;have:=lower g;omega
 have budget: 1≤c-b-dp:=by
   obtain ⟨_,_,_,pay⟩:=tiny
   exact (pay g).2.1
 have fits:s≤c:=by omega
 have equal:c-s=c-b-dp:=by omega
 refine ⟨mb,mk,size,fits,equal,?_⟩
 intro both
 let fixed:Fin s↪Fin r:=finSumFinEquiv.symm.toEmbedding.trans both
 obtain ⟨Z0,Q,_,_,split,preserve⟩:=original_receiver_third_quotient_survives_all_outside_placements1225
   fixed fits (0:Matrix (Fin r) (Fin c) ℂ)
 exact ⟨Z0,Q,split,fun Z h=>preserve Z (fun j=>h (finSumFinEquiv.symm j))⟩

#print axioms realSize
theorem tiny193_exact_card_outside_both_fixed_original_owners1225_actualtwo_dec26
 {a b t:ℕ}(ha:13≤a)(tiny:Core a b t)(g:Fin a):
 let c:=L a b+t; let r:=expected a b c; let P:=(finRotate a).symm
 let M:=balancedOwner100 a r; let d:=thirdDegree100 a b r
 ∀ fixed:(Fin (M g) ⊕ Fin (M (P g))) ↪ Fin r,
 Fintype.card {x:Fin r // x∉Set.range fixed}=r-b-d (P g) := by
 classical
 dsimp only
 intro fixed
 let c:=L a b+t; let r:=expected a b c; let m:=r/a; let D:=2*m-b
 let M:=balancedOwner100 a r; let P:=(finRotate a).symm
 have hD:0<D:=tiny.1
 have ap:0<a:=by omega
 have hg:m≤M g:=(balanced_owner_bounds100 ap g).1
 have hp:m≤M (P g):=(balanced_owner_bounds100 ap (P g)).1
 have big:b≤M (P g)+M g:=by dsimp [D] at hD;omega
 have deg:thirdDegree100 a b r (P g)=M (P g)+M g-b:=by
   change M (P g) + M ((finRotate a) ((finRotate a).symm g)) - b = M (P g) + M g - b
   rw [Equiv.apply_symm_apply]
 rw [Fintype.card_subtype_compl (fun x:Fin r=>x∈Set.range fixed)]
 simp only [Fintype.card_range,Fintype.card_sum,Fintype.card_fin]
 change r-(M g+M (P g))=r-b-thirdDegree100 a b r (P g)
 rw [deg]; omega
#print axioms tiny193_exact_card_outside_both_fixed_original_owners1225_actualtwo_dec26
theorem tiny193_realize_original_outside_slots_on_the_same_flow1225_actualtwo_dec26
 {a b t:ℕ}(ha:13≤a)(tiny:Core a b t)(g:Fin a):
 let c:=L a b+t; let r:=expected a b c; let P:=(finRotate a).symm
 let M:=balancedOwner100 a r; let d:=thirdDegree100 a b r
 let e:=c-b-d (P g); let k:=b-M g; let sg:=r*(L a b+c)-a*b*c
 ∀ A B:Fin a→ℕ,
 (∀i,A i+B (P i)=nativeZtoTwoU6 a b c r sg i) →
 ∀ n:ℕ,∀ w:Fin n→Fin e→ℕ,∀ {R O:Type} [Fintype R] [Fintype O],
 ∀ (pin:R↪O) (outside:O↪Fin r) (packet:R→Fin n) (localPos:R→Fin e),
 Fintype.card O=r-b-d (P g) →
 Fintype.card R≤M (P (P g))+M (P (P (P g))) →
 (∑i,∑s,w i s)=Fintype.card R+(A (P (P g))+B (P (P (P g)))) →
 (∀i s,w i s≤16) →
 ∀ Q:Matrix (Fin c) (Fin e) ℂ,(∃L:Matrix (Fin e) (Fin c) ℂ,L*Q=1) →
 ∀ Z0:Matrix (Fin r) (Fin c) ℂ,
 ∃pi:Fin n→Equiv.Perm (Fin e), let load:=fun s=>∑i,w i (pi i s)
 (∀s,load s≤k) ∧
 ∃ fill:(Σ s:Fin e,Fin (k-load s))↪{x:O // x ∉Set.range pin},
 ∃ Z:Matrix (Fin r) (Fin c) ℂ,
 (∀j,vecMul (Z (outside (pin j))) Q=(1:Matrix (Fin e) (Fin e) ℂ) ((pi (packet j)).symm (localPos j))) ∧
 (∀j,vecMul (Z (outside (fill j).1)) Q=(1:Matrix (Fin e) (Fin e) ℂ) j.1) ∧
 (∀i,(∀j,outside (pin j)≠i)→(∀j,outside (fill j).1≠i)→Z i=Z0 i) := by
 classical
 dsimp only
 intro A B hab n w R O _ _ pin outside packet pos hO hr hw hc Q split Z0
 let c:=L a b+t; let r:=expected a b c; let P:=(finRotate a).symm
 let M:=balancedOwner100 a r; let d:=thirdDegree100 a b r
 let e:=c-b-d (P g); let k:=b-M g; let sig:=r*(L a b+c)-a*b*c
 let D:=A (P (P g))+B (P (P (P g)))
 have flow:D=k*e-(r-b-d (P g))+balancedOwner100 a sig g :=
   tiny193_same_flow_at_actual_receiver_dec25 A B hab g
 refine physical_receiver_from_same_permutation_and_original_split1225 pin outside packet pos w hw ?_ ?_ Q split Z0
 · refine original_packet_placement_pays_every_row735 w (d:=15)
      (fun i u v=>by have := hc i u;omega) ?_
   let m:=r/a
   have ap:0<a:=by omega
   obtain ⟨_,_,_,pay⟩:=tiny
   have h:=pay g
   change _ ∧ _ ∧ r-b-d (P g)≤k*e ∧ 2*(m+1)+(e-1)*15+balancedOwner100 a sig g≤r-b-d (P g) at h
   have h1:M (P (P g))≤m+1:=(balanced_owner_bounds100 ap _).2
   have h2:M (P (P (P g)))≤m+1:=(balanced_owner_bounds100 ap _).2
   change Fintype.card R≤M (P (P g))+M (P (P (P g))) at hr
   change (∑i,∑s,w i s)=Fintype.card R+D at hw
   change (∑i,∑s,w i s)+(e-1)*15≤k*e
   omega
 · change k*e≤Fintype.card O+D
   change Fintype.card O=r-b-d (P g) at hO
   omega
#print axioms tiny193_realize_original_outside_slots_on_the_same_flow1225_actualtwo_dec26
theorem tiny193_physical_original_arm_plan_fills_the_true_receiver1225_actualtwo_dec26
 {a b t:ℕ}(ha:13≤a)(tiny:Core a b t)(g:Fin a):
 let c:=L a b+t;let r:=expected a b c;let P:=(finRotate a).symm
 let M:=balancedOwner100 a r;let d:=thirdDegree100 a b r
 let e:=c-b-d (P g);let k:=b-M g;let sig:=r*(L a b+c)-a*b*c
 ∀A B:Fin a→ℕ,(∀i,A i+B (P i)=nativeZtoTwoU6 a b c r sig i) →
 ∀fixed:(Fin (M g)⊕Fin (M (P g)))↪Fin r, let O:={z:Fin r // z∉Set.range fixed}
 ∀n:ℕ,∀p:Fin n→ℕ,let R:=Σi,Fin (p i)
 let Don:=Fin (M (P (P g)))⊕Fin (M (P (P (P g))))
 ∀don:Don↪O,∀selected:R↪Don,let pin:=selected.trans don
 ∀_pos:∀i,Fin (p i)↪Fin e,∀arms:∀i,Fin (p i)→ℕ,
 (∀i j, arms i j≤15) → (∑ i,∑ j,arms i j)=A (P (P g))+B (P (P (P g))) →
 ∀Q:Matrix (Fin c) (Fin e) ℂ,(∃L:Matrix (Fin e) (Fin c) ℂ,L*Q=1) →
 ∀ Z0:Matrix (Fin r) (Fin c) ℂ,
 ∃ sl:∀i,Fin (p i)↪Fin e,
 let load:=fun s=>∑i,∑j,if sl i j=s then 1+arms i j else 0
 (∀s,load s≤k) ∧
 ∃ fill:(Σs:Fin e,Fin (k-load s))↪{z:O // z∉Set.range pin},
 ∃ Z:Matrix (Fin r) (Fin c) ℂ,
 (∀j:R,vecMul (Z (pin j).1) Q=(1:Matrix (Fin e) (Fin e) ℂ) (sl j.1 j.2)) ∧
 (∀j,vecMul (Z (fill j).1.1) Q=(1:Matrix (Fin e) (Fin e) ℂ) j.1) ∧
 (∀ j,Z (fixed j)=Z0 (fixed j)) := by
 classical
 dsimp only
 intro A B hab fixed n p don selected pos arms hmax mass Q split Z0
 let pin:=selected.trans don
 have bound:=Fintype.card_le_of_embedding selected
 simp only[Fintype.card_sum,Fintype.card_fin] at bound
 let O:={z // z∉Set.range fixed}
 let R:=Σi,Fin (p i)
 let outside:O↪_:=Function.Embedding.subtype _
 let w:=fun i=>packetMarkWeight1225 (pos i) (arms i)
 have card:=tiny193_exact_card_outside_both_fixed_original_owners1225_actualtwo_dec26 ha tiny g fixed
 have weight:=original_reserved_packet_total_counts_real_marks_and_transfer_arms1225 p pos arms
 rw [mass] at weight
 have cap:∀i s,w i s≤16:=fun i=>original_reserved_packet_weight_bound_from_its_own_arms1225 (pos i) (arms i) (fun j=>by have:=hmax i j;omega)
 obtain ⟨pi,hcap,fill,Z,hr,hf,hk⟩:=tiny193_realize_original_outside_slots_on_the_same_flow1225_actualtwo_dec26 ha tiny g A B hab n w pin outside (fun j=>j.1) (fun j=>pos j.1 j.2) card bound weight cap Q split Z0
 let sl:=fun i=>(pos i).trans (pi i).symm.toEmbedding
 have eq:(fun s=>∑i,w i (pi i s))=(fun s=>∑i,∑j,if sl i j=s then 1+arms i j else 0):=by
   funext s; exact (original_inverse_packet_slots_really_count_those_marks_only1225 p pos arms pi s).1
 let c:=L a b+t
 let rm:=expected a b c
 let pm:=(finRotate a).symm
 let e:=c-b-thirdDegree100 a b rm (pm g)
 let k:=b-balancedOwner100 a rm g
 let full (count:Fin e→ℕ):Prop:=
   (∀s,count s≤k) ∧
   ∃ f:(Σs:Fin e,Fin (k-count s))↪{z:O // z∉Set.range pin},
   ∃ Y:Matrix (Fin rm) (Fin c) ℂ,
   (∀j:R,vecMul (Y (pin j).1) Q=(1:Matrix (Fin e) (Fin e) ℂ) (sl j.1 j.2)) ∧
   (∀j,vecMul (Y (f j).1.1) Q=(1:Matrix (Fin e) (Fin e) ℂ) j.1) ∧
   (∀j,Y (fixed j)=Z0 (fixed j))
 have all:full (fun s=>∑i,w i (pi i s)):=by
   refine ⟨hcap,fill,Z,hr,hf,?_⟩
   intro j
   exact hk (fixed j)
    (fun u h=>(pin u).property ⟨j,h.symm⟩)
    (fun u h=>(fill u).1.property ⟨j,h.symm⟩)
 exact ⟨sl,Eq.mp (congrArg full eq) all⟩
#print axioms tiny193_physical_original_arm_plan_fills_the_true_receiver1225_actualtwo_dec26
theorem places
 {a b t:ℕ}(ha:13≤a)(wide:65≤b)(hfit:u5OriginalRealTwoPacketSeatsDec26 a b t)(tiny:Core a b t)(g:Fin a):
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
 have pay:=tiny193_physical_original_arm_plan_fills_the_true_receiver1225_actualtwo_dec26 ha tiny g A B flow both n p don sel
 dsimp only at pay
 rw[←dim] at pay
 obtain ⟨sl,room,fill,Z,hp,hf,hk⟩:=pay pos arms cap amount Q split.lifted Z0
 exact ⟨Q,sl,room,fill,Z,(keep Z hk).2,hp,hf⟩

#print axioms places
theorem singleSplit
 {a b t:ℕ}(ha:13≤a)(wide:65≤b)(hfit:u5OriginalRealTwoPacketSeatsDec26 a b t)(tiny:Core a b t):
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
 have bw:65≤b:=wide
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
theorem donors
 {a b t:ℕ}(ha:13≤a)(wide:65≤b)(hfit:u5OriginalRealTwoPacketSeatsDec26 a b t)(tiny:Core a b t):
 let c:=L a b+t;let r:=expected a b c;let M:=balancedOwner100 a r;let d:=thirdDegree100 a b r
 ∃L R:Fin a→List ℕ,∃side:∀i,Fin (d i)⊕Fin (d i)→Bool,
 ∃mass:∀i,(L i++R i).sum+(2*d i+1)=M i,
 (∀i,∀z∈L i++R i,d i+1≤z ∧ z≤2*d i+1) ∧
 (∀i,b-M (finRotate a i)+d i=M i) ∧
 ∀g:Fin a,∀E:(Σi,Fin (M i))↪Fin r,actualABEveryNativeThirdSeat1225 (b:=b) (c:=c) M d L R mass side g E:=by
 classical
 let c:=L a b+t
 let r:=expected a b c
 let M:=balancedOwner100 a r
 let d:=thirdDegree100 a b r
 let N:=finRotate a
 let P:=N.symm
 obtain ⟨A,B,Ls,Rs,side,_,flow,data⟩:=singleSplit ha wide hfit tiny
 let mass:=fun i=>(data i).1
 refine ⟨Ls,Rs,side,mass,fun i=>(data i).2.1,fun i=>(data i).2.2.2.2.2.1,?_⟩
 intro g E
 let old:=P g
 let i:=P old
 let j:=P i
 let s:=M g+M old
 let e:=c-s
 have ai:N (N i)=g:=by simp [i,old,P]
 have bj:N (N (N j))=g:=by simp [j,i,old,P]
 have dims:=realSize ha wide hfit tiny g
 have ex:e=c-b-d old:=dims.2.2.2.2.1
 have cap2:2*d i+1≤e:=by
    have wh:2*d i+1≤c-b-d (P (N (N i))):=(data i).2.2.1
    rw[ai,←ex] at wh;exact wh
 have cap3:2*d j+1≤e:=by
    have wh:2*d j+1≤c-b-d (P (N (N (N j)))):=(data j).2.2.2.1
    rw[bj,←ex] at wh;exact wh
 obtain ⟨fixed,don,l0,l1,l2,l3⟩:=original_four_cyclic_fibres_all_read_their_true_raw_mark1225
    (by omega : 4≤a) M g E
 let S:=TinyReceiverPacketSite1225 (Ls i) (Rs j)
 let tags:Fin (Fintype.card S)≃S:=(Fintype.equivFin S).symm
 let sizes:=tinyReceiverPacketSize1225 (Ls i) (Rs j) (d i) (d j)
 let p:=fun v=>sizes (tags v)
 let arms:=fun v=>tinyReceiverPacketActualArms1225 (Ls i) (Rs j) (d i) (d j) (side i) (side j) (tags v)
 let rho:=Equiv.sigmaCongrLeft (β:=fun u=>Fin (sizes u)) tags
 let sel:=((rho.trans (reserveMarkTag1225 (Ls i) (Rs j) (d i) (d j))).toEmbedding).trans
    (actualABWholeAndBothSpecialsGoInsideOriginalTwoDonorBlocks1225 (Ls i) (Rs i) (Ls j) (Rs j)
       (2*d i+1) (2*d j+1) (M i) (M j) (mass i) (mass j))
 obtain ⟨positions,_,armBound,amount⟩:=true_receiver_two_donors_realize_the_whole_physical_packet_port1225
    (Ls i) (Rs i) (Ls j) (Rs j) (d i) (d j) e (M i) (M j) (A i) (B j) (side i) (side j)
    (mass i) (mass j) (data i).2.2.2.2.1 (data j).2.2.2.2.1 cap2 cap3
    (fun u=>((data i).2.1 _ (List.mem_append_left _ (List.get_mem (Ls i) u))).2)
    (fun u=>((data j).2.1 _ (List.mem_append_right _ (List.get_mem (Rs j) u))).2)
    (data i).2.2.2.2.2.2.1 (data j).2.2.2.2.2.2.2
 let pos:=fun u=>Classical.choice (positions u)
 obtain ⟨Q,sl,cap,fill,Z,split,onP,onF⟩:=places
    ha wide hfit tiny g A B flow fixed (Fintype.card S) p don sel pos arms armBound amount
 exact ⟨fixed,don,l0,l1,l2,l3,Q,sl,cap,fill,Z,split,onP,onF⟩

#print axioms donors
theorem authentic
 {a b t:ℕ}(ha:13≤a)(wide:65≤b)(hfit:u5OriginalRealTwoPacketSeatsDec26 a b t)(tiny:Core a b t):
 let _ : NeZero a:=⟨by omega⟩
 let c:=L a b+t;let r:=expected a b c;let M:=balancedOwner100 a r;let d:=thirdDegree100 a b r
 ∃L R:Fin a→List ℕ,∃side:∀i,Fin (d i)⊕Fin (d i)→Bool,∃mass:∀i,(L i++R i).sum+(2*d i+1)=M i,
 ∃fit:∀i,∀z∈L i++R i,d i+1≤z ∧ z≤2*d i+1,∃degree:∀i,b-M (finRotate a i)+d i=M i,
 let E:=originalTinyOwnerLabelToExactRawMark1225 (by omega : 0<a) L R d (fun i=>by simpa only[Nat.add_assoc] using mass i)
 ∀g:Fin a,originalRankedBankWithTrueDonorNames1225 (b:=b) (c:=c) (by omega : 4≤a) g M d L R mass side degree fit E:=by
 classical
 let _ : NeZero a:=⟨by omega⟩
 let c:=L a b+t
 let r:=expected a b c
 let M:=balancedOwner100 a r
 let d:=thirdDegree100 a b r
 obtain ⟨Ls,Rs,side,mass,fit,degree,place⟩:=donors ha wide hfit tiny
 let E:=originalTinyOwnerLabelToExactRawMark1225 (by omega : 0<a) Ls Rs d (fun i=>by simpa only[Nat.add_assoc] using mass i)
 refine ⟨Ls,Rs,side,mass,fit,degree,?_⟩
 dsimp only
 intro g
 have dims:=realSize ha wide hfit tiny g
 exact every_true_native_placed_receiver_gives_the_original_F121_polynomials_of_its_two_donors1225
   (by omega : 4≤a) g M d Ls Rs mass side degree fit E dims.1 dims.2.1 (place g E.toEmbedding)

#print axioms authentic
theorem grid
 {a b t:ℕ}(ha:13≤a)(wide:65≤b)(hfit:u5OriginalRealTwoPacketSeatsDec26 a b t)(tiny:Core a b t):
 let c:=L a b+t;GridSpan a b c (expected a b c):=by
 classical
 let _ : NeZero a:=⟨by omega⟩
 let c:=L a b+t
 let r:=expected a b c
 let M:=balancedOwner100 a r
 let d:=thirdDegree100 a b r
 let N:=finRotate a
 let P:=N.symm
 have ap:0<a:=by omega
 have four:4≤a:=by omega
 obtain ⟨A,B,side,mass,fit,degree,banks⟩:=authentic ha wide hfit tiny
 let E:=originalTinyOwnerLabelToExactRawMark1225 ap A B d (fun t=>by simpa only[Nat.add_assoc] using mass t)
 let e:=tiny_grouped_marks_equiv_dec25 ap A B d mass
 let auth:=fun g=>nativeOriginalDonorBlockAtItsTrueGlobalReceiver1225 (b:=b) four g M d A B mass side degree fit E
 obtain ⟨exponent,hp,hP⟩:=tiny_literal_one_global_exponent_dec25 A B d
 apply same_true_source_local_ranks_and_only_their_actual_transfers_give_the_root_GridSpan1225 ap A B d mass side exponent hp auth
 · intro g
   have identity:= (realSize ha wide hfit tiny g).2.2.1
   change M g+M (P g)=b+d (P g) at identity
   change b≤M g+M (P g)
   omega
 · exact banks
 · intro η guard g block source uv admissible l
   let T:=receiverReverseTag1225 g
   let m:=fun j:Fin (a-2)=>M (T j.succ)
   let k:=fun j:Fin (a-2)=>b-M (T j.castSucc)
   let j2:Fin (a-2):=⟨0,by omega⟩
   let j3:Fin (a-2):=⟨1,by omega⟩
   let i2:=T j2.succ
   let i3:=T j3.succ
   let FL:=fun u:Fin (A i2).length=>(fit i2 _ (List.mem_append_left _ (List.get_mem (A i2) u))).1
   let FR:=fun u:Fin (B i3).length=>(fit i3 _ (List.mem_append_right _ (List.get_mem (B i3) u))).1
   let deg:=fun j=>each_reverse_donor_degree_has_its_precise_two_original_physical_dimensions1225 g M d degree j
   let named:=trueBothDonorSiteSource1225 m k j2 j3 (A i2) (B i2) (A i3) (B i3) (d i2) (d i3)
     (side i2) (side i3) (mass i2) (mass i3) (deg j2) (deg j3) FL FR
   let allowed:=exactlyTheTrueOriginalTwoDonorRecipes1225 named
   let S:=tinyLiteralOriginalLimitDec25 e side (rawY η) (rawZ η) exponent
   let tag:=fun j (x:Fin (M (T j)))=>E ⟨T j,x⟩
   let pays:=fun u:TrueSourceLabel1225 m k=>
     allPolynomialsOfNamedActualSourceAreInTheOneLimit1225 g η S (tag u.1.succ) (tag u.1.castSucc) u.2
   have route:=original_reverse_initial_slots_are_the_true_two_and_three_step_donors1225 four g
   have step(j:Fin (a-2)):T j.castSucc=N (T j.succ):=((original_reverse_owner_order_has_its_actual_successor1225 g).2 j).symm
   have different(j:Fin (a-2)):T j.castSucc≠T j.succ:=by
      intro same
      have u: j.castSucc=j.succ:=(original_reverse_owner_order_visits_each_other_physical_owner_exactly_once1225
        (by omega : 2≤a) g).2.1 same
      have h:=congrArg Fin.val u
      change j.val=j.val+1 at h;omega
   have room:= (realSize ha wide hfit tiny g).1
   have Aread:= (the_one_true_native_donor_sends_all_polynomials_on_both_sides_to_the_real_recipient1225
     ap A B d i2 (T j2.castSucc) (step j2) (different j2) mass side exponent hp hP η guard
       (fun z h=>(fit i2 z h).1) (room (T j2.castSucc)) (deg j2)).1
   have Bread:= (the_one_true_native_donor_sends_all_polynomials_on_both_sides_to_the_real_recipient1225
     ap A B d i3 (T j3.castSucc) (step j3) (different j3) mass side exponent hp hP η guard
       (fun z h=>(fit i3 z h).1) (room (T j3.castSucc)) (deg j3)).2
   have tgt2:N (N i2)=g:=by
     have tag2:i2=P (P g):=route.2.1
     rw[tag2];simp only[P,Equiv.apply_symm_apply]
   have tgt3:N (N (N i3))=g:=by
     have tag3:i3=P (P (P g)):=route.2.2.2.1
     rw[tag3];simp only[P,Equiv.apply_symm_apply]
   have transferAt(u:TrueSourceLabel1225 m k)(dst:Fin a)(eq:dst=g):
     allPolynomialsOfNamedActualSourceAreInTheOneLimit1225 dst η S (tag u.1.succ) (tag u.1.castSucc) u.2 → pays u:=by
     exact fun whole=>(congrArg (fun v=>allPolynomialsOfNamedActualSourceAreInTheOneLimit1225 v η S
       (tag u.1.succ) (tag u.1.castSucc) u.2) eq).mp whole
   have actual(z:TrueSourceLabel1225 m k)(origin:z∈allowed):pays z:=by
      rcases origin with ⟨j,x,rfl⟩|⟨site,v,rfl⟩
      · intro R o par _ q
        exact true_ordinary_filler_recipe_at_any_receiver_consumes_its_single_actual_raw_row1225 e side η exponent
           g (tag j.succ) (tag j.castSucc) x R o par q
      · rcases site with (h|⟨⟩)|(h|⟨⟩)
        · exact transferAt _ _ tgt2 (Aread (.inl h) v)
        · exact transferAt _ _ tgt2 (Aread (.inr ()) v)
        · exact transferAt _ _ tgt3 (Bread (.inl h) v)
        · exact transferAt _ _ tgt3 (Bread (.inr ()) v)
   obtain ⟨j,n,ev,C,ok,physical,rfl⟩:=source
   exact actual ⟨j,n,ev⟩ ok C physical uv admissible l

#print axioms grid
end
end RectangularH3.Backwards107.YearEnd.Two28
