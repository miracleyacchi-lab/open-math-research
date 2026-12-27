import U4Seats100OriginalPacketsAndSizesDec27
namespace RectangularH3.Backwards107.YearEnd.Seats100
open RectangularH3.Packet RectangularH3.PaperPencil RectangularH3.EarlyTransport46 Matrix MvPolynomial
open scoped BigOperators Classical
noncomputable section
local instance (p : List ℕ) : Fintype (PacketLabelsDec25 p) := by unfold PacketLabelsDec25;infer_instance
local instance (p q : List ℕ) : Fintype (TinyReceiverPacketSite1225 p q) := by unfold TinyReceiverPacketSite1225;infer_instance
set_option maxHeartbeats 2000000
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
end
end RectangularH3.Backwards107.YearEnd.Seats100
