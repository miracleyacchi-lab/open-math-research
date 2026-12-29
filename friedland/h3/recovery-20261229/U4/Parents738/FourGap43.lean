import FCBanks43
import V24Degree
set_option Elab.async false

/- V24Seats100.lean -/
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
theorem donors
 {a b t:ℕ}(ha:13≤a)(wide:100≤b)(hfit:u5OriginalRealTwoPacketSeatsDec26 a b t)(tiny:U5PositiveLowPhysicalCoreDec26 a b t):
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
 {a b t:ℕ}(ha:13≤a)(wide:100≤b)(hfit:u5OriginalRealTwoPacketSeatsDec26 a b t)(tiny:U5PositiveLowPhysicalCoreDec26 a b t):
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
 {a b t:ℕ}(ha:13≤a)(wide:100≤b)(hfit:u5OriginalRealTwoPacketSeatsDec26 a b t)(tiny:U5PositiveLowPhysicalCoreDec26 a b t):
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
end RectangularH3.Backwards107.YearEnd.Seats100

/- V24Mid4.lean -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.EarlyTransport46 RectangularH3.PaperPencil
namespace RectangularH3.V24Central
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

/-- Consume the original h'=2 geometry whenever it fits. -/
theorem gridFromTwo100 {a b c : ℕ} (ha : 25≤a) (wide : 4*a≤b)
    (lo : L a b+5≤c) (cap : c≤L a b+27) (two : twoAt a b c) :
    GridSpan a b c (expected a b c) := by
  have e : L a b+(c-L a b)=c := by omega
  obtain ⟨_,pos,sm,_,_,cost⟩ := baseData4 ha wide lo cap
  have seat := u5_both_actual_receiver_seats_from_true_half_offset_only_dec26 a b (c-L a b)
    (by omega) (by omega) (by omega)
  have core : U5PositiveLowPhysicalCoreDec26 a b (c-L a b) := by
    unfold U5PositiveLowPhysicalCoreDec26
    dsimp only
    rw [show a+b-2+(c-L a b)=c from e]
    exact ⟨pos,sm,two,cost⟩
  have out := Seats100.grid
      (by omega : 13 ≤ a) (by omega : 100 ≤ b) seat core
  change GridSpan a b (L a b+(c-L a b)) (expected a b (L a b+(c-L a b))) at out
  rwa [e] at out

theorem mid4 {a b c : ℕ} (ha : 25≤a) (wide : 4*a≤b)
    (lo : L a b+13≤c) (cap : c≤L a b+27) : GridSpan a b c (expected a b c) := by
  let r:=expected a b c
  let m:=r/a
  let W:=a+b-2+c
  let t:=c-L a b
  let N:=finRotate a
  have tl : 13≤t := by unfold t;omega
  have tu : t≤27 := by unfold t;omega
  have hc : a+b-2+t=c := by unfold t L at *;omega
  have wt : W+t=2*c := by unfold W;omega
  have wp : 0<W := by unfold W;omega
  obtain ⟨bot,_⟩ := native_rank_slack_738 a b c (by omega) (by omega)
  change a*b*c≤r*W at bot
  have many : 5*W≤b*t := by
    have v := Nat.mul_le_mul_right (t-13) (show 5≤b by omega)
    have z := congrArg (fun x:ℕ=>b*x) (Nat.sub_add_cancel tl)
    rw [Nat.mul_add] at z
    unfold W
    omega
  have de : b+5 ≤ 2*r/a := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    apply Nat.le_of_mul_le_mul_right _ wp
    nlinarith only [bot,Nat.mul_le_mul_left a many,congrArg (fun z:ℕ=>a*b*z) wt]
  have lo5 : L a b+5≤c := by omega
  obtain ⟨_,pos,_,pts,⟨F,bd,h⟩,_⟩ := baseData4 ha wide lo5 cap
  change 1≤2*m-b at pos
  have fits (i : Fin a) : F i ≤ nativeSupplyU6 a b r i := by
    have d : 5 ≤ thirdDegree100 a b r i := by
      have := (balanced_owner_pair_bounds100 (R:=r) (show 0<a by omega) i).1
      unfold thirdDegree100
      omega
    have strength : 4≤2*m-b := by
      have u := (Nat.le_div_iff_mul_le (show 0<a by omega)).mp de
      have v : r<(m+1)*a := (Nat.div_lt_iff_lt_mul (show 0<a by omega)).mp (Nat.lt_succ_self _)
      by_contra! h
      have p := Nat.mul_le_mul_right a (show 2*m+2≤b+5 by omega)
      nlinarith only [u,v,p]
    have bm := (pts i).2.2.1
    have z : 2*b+t+a≤m*5 := by omega
    exact (bd i).trans (z.trans (Nat.mul_le_mul bm d))
  exact gridFromTwo100 ha wide lo5 cap (two_receivers_from_single_residual738 N N.symm N.apply_symm_apply
    N.symm_apply_apply _ _ F h fits)
#print axioms gridFromTwo100
#print axioms mid4
end RectangularH3.V24Central

/- V24Short100.lean -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.PaperPencil
open RectangularH3.EarlyTransport46 RectangularH3.Backwards107.YearEnd
namespace RectangularH3.V24Central
set_option maxHeartbeats 2500000

/-- V.6, second test. Here one preceding owner suffices for the interval bound,
so only the first two of the four allowed destinations are needed. -/
def Cut100 (a b c r t m D sig A S n l : ℕ) : Prop :=
  13≤a ∧ 100≤b ∧ a+b-2+t=c ∧ r/a=m ∧ 2*m=b+D ∧
  sig=r*(a+b-2+c)-a*b*c ∧ sig/a+1 ≤ S ∧
  (a-1)*(2*b+t+a-4)+4*a < a*(A+1) ∧
  0<D ∧ D<14 ∧ (A≤m*D ∨ (∃ q, A≤q*m ∧ b+q≤2*r/a)) ∧ l+D+2+b=c ∧
  a≤l ∧ l+2≤a+30 ∧ 2*(D+2)+1≤l ∧
  3≤n ∧ n*(D+3)+3≤m ∧ m+1≤n*l ∧
  r-b-D≤(b-(m+1))*l ∧
  4*(m+1)+15*(a+30)+S+b+D+2≤r

theorem gridCut100 {a b c r t m D sig A S n l : ℕ}
    (hr : expected a b c = r) (cert : Cut100 a b c r t m D sig A S n l) :
    GridSpan a b c r := by
  obtain ⟨ha,hb,hc,hm,hd,hs,hS,hA,pos,lo,cut,el,la,ul,seats,n3,plen,nl,cell,cash⟩ := cert
  let _ : NeZero a := ⟨by omega⟩
  have pa : 0<a := by omega
  let M := balancedOwner100 a r
  let d := thirdDegree100 a b r
  let N := finRotate a
  let sg := balancedOwner100 a sig
  have mb (i : Fin a) : m ≤ M i ∧ M i ≤ m+1 := hm ▸ balanced_owner_bounds100 (R:=r) pa i
  have sb (i : Fin a) : sg i ≤ S := (balanced_owner_bounds100 (R:=sig) pa i).2.trans hS
  have dd (i : Fin a) : D ≤ d i ∧ d i ≤ D+2 := by
    change D ≤ M i + M (N i) - b ∧ M i + M (N i) - b ≤ D+2
    have := mb i
    have := mb (N i)
    omega
  have ce (i : Fin a) : r-b-d i ≤ (b-M (N i))*(c-b-d i) := by
    have := dd i
    have := mb (N i)
    exact le_trans (by omega : r-b-d i ≤ r-b-D)
      (cell.trans (Nat.mul_le_mul (by omega) (by omega)))
  obtain ⟨base,bd,fl⟩ := fluxBox (A:=A) ha (show 0<b by omega) hc hr hs
    (by omega) (by omega) hA (by omega) (by omega)
  have flow (i : Fin a) : base i+nativeZtoTwoU6 a b c r sig i =
      base (N.symm i)+nativeSupplyU6 a b r i := by
    have paid := ce (N i)
    have f : M i*d i+base (N.symm i)+(r-b-d (N i)) =
        (b-M (N (N i)))*(c-b-d (N i))+base i+sg (N (N i)) := fl i
    change base i+((b-M (N (N i)))*(c-b-d (N i))-(r-b-d (N i))+sg (N (N i))) = base (N.symm i)+M i*d i
    omega
  have fits (i : Fin a) : base i ≤ nativeSupplyU6 a b r i := by
    rcases cut with one|⟨q,ab,dh⟩
    · exact (bd i).trans (one.trans (Nat.mul_le_mul (mb i).1 (dd i).1))
    have x := (balanced_owner_pair_bounds100 (R:=r) pa i).1
    have price : q≤d i := by unfold d thirdDegree100;omega
    rw [Nat.mul_comm] at ab
    exact (bd i).trans (ab.trans (Nat.mul_le_mul (mb i).1 price))
  have pair := two_receivers_from_single_residual738 N N.symm N.apply_symm_apply
    N.symm_apply_apply (nativeSupplyU6 a b r) (nativeZtoTwoU6 a b c r sig) base flow fits
  have eq : L a b+t = c := hc
  have sl : r*(L a b+c)-a*b*c=sig := hs.symm
  have ds : 2*m-b=D := by omega
  have chair : u5OriginalRealTwoPacketSeatsDec26 a b t := by
    unfold u5OriginalRealTwoPacketSeatsDec26
    dsimp only
    rw [eq,hr]
    intro i
    have h := dd i
    have y := dd (N.symm (N (N i)))
    have z := dd (N.symm (N (N (N i))))
    change 2*d i+1 ≤ c-b-d (N.symm (N (N i))) ∧ 2*d i+1 ≤ c-b-d (N.symm (N (N (N i))))
    omega
  have core : U5PositiveLowPhysicalCoreDec26 a b t := by
    unfold U5PositiveLowPhysicalCoreDec26
    dsimp only
    rw [hc,hr,hm,ds,←hs]
    refine ⟨pos,lo,pair,?_⟩
    intro i g
    have mi := mb i
    have di := dd i
    have dg := dd (N.symm g)
    have s := sb g
    have lowN : n ≤ (M i - 3)/(d i+1) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have := Nat.mul_le_mul_left n (show d i+1 ≤ D+3 by omega)
      omega
    have ck := ce (N.symm g)
    rw [N.apply_symm_apply] at ck
    have nn := nl.trans (Nat.mul_le_mul lowN (show l≤c-b-d (N.symm g) by omega))
    refine ⟨⟨n3.trans lowN,mi.2.trans nn⟩,?_,ck,?_⟩
    · change a≤c-b-d (N.symm g) ∧ c-b-d (N.symm g)≤a+30
      omega
    · change 4*(m+1)+15*(a+30)+sg g ≤ r-b-d (N.symm g)
      omega
  have out := Seats100.grid
      (by omega : 13 ≤ a) hb chair core
  change GridSpan a b (L a b+t) (expected a b (L a b+t)) at out
  rwa [eq,hr] at out
def Two100 (a b c r t m D sig A S n l : ℕ) : Prop :=
  13≤a ∧ 100≤b ∧ a+b-2+t=c ∧ r/a=m ∧ 2*m=b+D ∧
  sig=r*(a+b-2+c)-a*b*c ∧ sig/a+1 ≤ S ∧
  (a-1)*(2*b+t+a-4)+4*a < a*(A+1) ∧
  0<D ∧ D<14 ∧ (A≤m*D ∨ (A≤5*m ∧ b+5≤2*r/a)) ∧ l+D+2+b=c ∧
  a≤l ∧ l+2≤a+30 ∧ 2*(D+2)+1≤l ∧
  3≤n ∧ n*(D+3)+3≤m ∧ m+1≤n*l ∧
  r-b-D≤(b-(m+1))*l ∧
  4*(m+1)+15*(a+30)+S+b+D+2≤r

theorem shortGrid100 {a b c r t m D sig A S n l : ℕ}
    (hr : expected a b c = r) (cert : Two100 a b c r t m D sig A S n l) :
    GridSpan a b c r := by
  obtain ⟨a1,w,z,m0,d0,s,sc,u,dl,du,cut,later⟩ := cert
  exact gridCut100 (t:=t) (m:=m) (D:=D) (sig:=sig) (A:=A) (S:=S) (n:=n) (l:=l)
    hr ⟨a1,w,z,m0,d0,s,sc,u,dl,du,cut.imp_right (fun h=>⟨5,h⟩),later⟩
#print axioms gridCut100
#print axioms shortGrid100
end RectangularH3.V24Central

/- V24LowFour.lean -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.EarlyTransport46 RectangularH3.PaperPencil
namespace RectangularH3.V24Central
set_option maxHeartbeats 1800000


theorem beyond27 {a b c : ℕ} (ha : 25≤a) (bw : 4*a≤b)
    (lo : L a b+28≤c) (small : 2*(expected a b c/a)-b<14) :
    GridSpan a b c (expected a b c) := by
  let t := c-L a b
  let r := expected a b c
  let m := r/a
  let D := 2*m-b
  let W := a+b-2+c
  let S := b/6
  let sig := r*W-a*b*c
  let A := 2*b+t+a
  let n := (m-3)/16
  let l := c-b-D-2
  have hc : a+b-2+t=c := by unfold t L at *;omega
  have ht : 28≤t := by unfold t;omega
  have hb : 100≤b := by omega
  change D<14 at small
  have bl := (degree13 (by omega) (by omega) hc (show expected a b c=r from rfl)
      (show r/a=m from rfl)).1
  change b*t+b*W<(2*m+2)*W at bl
  have lt : b*t<(D+2)*W := by
    have z := Nat.mul_le_mul_right W (show 2*m+2 ≤ b+(D+2) by unfold D;omega)
    rw [Nat.add_mul b] at z
    omega
  have dl : 9≤D := by
    by_contra! y
    have x := Nat.mul_le_mul_right W (show D+2≤10 by omega)
    have p := Nat.mul_le_mul_right (t-28) hb
    rw [Nat.mul_sub 100,Nat.mul_sub b] at p
    have := Nat.mul_le_mul_left b ht
    unfold W at *
    omega
  have hd : 2*m=b+D := by unfold D at *;omega
  have tu : t≤D+32 := by
    by_contra! y
    have h : b*t<2*b*(D+2)+15*(2*a+t-4) := by
      have w : W=2*b+(2*a+t-4) := by unfold W;omega
      rw [w,Nat.mul_add,Nat.mul_comm (D+2) (2*b)] at lt
      exact lt.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : D+2≤15)) _)
    have h2 := Nat.mul_le_mul_right (t-(D+33)) hb
    rw [Nat.mul_sub 100,Nat.mul_sub b,Nat.mul_add b D,Nat.mul_add 100 D] at h2
    have h3 := Nat.mul_le_mul_left b (show D+33≤t by omega)
    rw [Nat.mul_add] at h3
    have h4 := Nat.mul_le_mul_left b (show D≤13 by omega)
    rw [Nat.mul_add, Nat.mul_assoc 2 b D] at h
    omega
  have sl : sig/a+1≤S := by
    have z := (native_rank_slack_738 a b c (by omega) (by omega)).2
    change r*W<a*b*c+W at z
    have u : sig<W := by unfold sig;omega
    have := Nat.div_mul_le_self sig a
    have := Nat.mul_le_mul_left (sig/a) ha
    unfold W at u
    unfold S
    omega
  have ml : m*a ≤ r := Nat.div_mul_le_self r a
  have mh : r < (m+1)*a := (Nat.div_lt_iff_lt_mul (by omega : 0<a)).mp (Nat.lt_succ_self _)
  have am := Nat.mul_le_mul_right m ha
  rw [Nat.mul_comm a m] at am
  have ln : a+11 ≤ l := by unfold l;omega
  have nl : m+1≤n*l := by
    have u := Nat.mul_le_mul_left n (show 25≤l by omega)
    unfold n at *;omega
  have len : n*(D+3)+3 ≤ m := by
    have u := Nat.mul_le_mul_left n (show D+3≤16 by omega)
    unfold n at *;omega
  have pay : r-b-D ≤ (b-(m+1))*l := by
    have z := Nat.mul_le_mul_left a (show m≤b-(m+1)+14 by omega)
    have x := Nat.mul_le_mul_left (b-(m+1)) ln
    nlinarith only [mh,z,x,show 4*a≤b from bw,ha,Nat.zero_le D,Nat.zero_le ((b-(m+1))*l),
      show r-b-D+b+D≤r by omega,show a≤b-(m+1) by omega]
  have cost : A≤m*D := by
    have := Nat.mul_le_mul_left m dl
    unfold A
    omega
  exact shortGrid100 (t:=t) (m:=m) (D:=D) (sig:=sig) (A:=A) (S:=S) (n:=n) (l:=l)
    rfl ⟨by omega,hb,hc,rfl,hd,rfl,sl,sharpA13 (by omega),by omega,small,.inl cost,
     by unfold l;omega,by omega,by unfold l;omega,by unfold l;omega,by unfold n;omega,len,nl,pay,
     by unfold S;omega⟩

theorem initial4 {a b c : ℕ} (ha : 25≤a) (bw : 4*a≤b)
    (lo : L a b+5≤c) (cap : c≤L a b+27 ∨ 2*(expected a b c/a)-b<14) :
    GridSpan a b c (expected a b c) := by
  by_cases small : c≤L a b+12
  · exact first4Grid ha ⟨bw,.inr (by omega)⟩ lo (by omega)
  by_cases mid : c≤L a b+27
  · exact mid4 ha bw (by omega) mid
  exact beyond27 ha bw (by omega) (cap.resolve_left mid)
#print axioms beyond27
#print axioms initial4
end RectangularH3.V24Central
