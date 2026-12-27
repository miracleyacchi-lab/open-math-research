import U4Seats100OriginalDonorsAndAuthenticDec27
namespace RectangularH3.Backwards107.YearEnd.Seats100
open RectangularH3.Packet RectangularH3.PaperPencil RectangularH3.EarlyTransport46 Matrix MvPolynomial
open scoped BigOperators Classical
noncomputable section
local instance (p : List ℕ) : Fintype (PacketLabelsDec25 p) := by unfold PacketLabelsDec25;infer_instance
local instance (p q : List ℕ) : Fintype (TinyReceiverPacketSite1225 p q) := by unfold TinyReceiverPacketSite1225;infer_instance
set_option maxHeartbeats 2000000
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
