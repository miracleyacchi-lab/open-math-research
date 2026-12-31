import FAV24IncidenceCoordReceiverV2_2039
open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section
variable {a b c r k ell:Nat} (P:IncPlan a b r)

theorem incCoordinateReceiver
 (Y:Fin r→Fin b→ℂ) (Z:Fin r→Fin c→ℂ) (g:Fin a)
 (eB:Fin k↪Fin b) (eC:Fin ell↪Fin c) (p:Fin k)
 (own:∀u:Fin b,u∉Set.range eB→∃h:Fin (P.M g),Y (incPoint P g h)=Packet.axis u)
 (fixed:∀u:Fin c,u∉Set.range eC→
   (∃h:Fin (P.M g),Z (incPoint P g h)=Packet.axis u) ∨
   (∃i:Fin a,∃h:Fin (P.M i),g∈P.full i ∧ Z (incPoint P i h)=Packet.axis u))
 (V:Fin ell→Matrix (Fin k) (Fin b) ℂ) (mark:Fin ell→Fin k→Fin r)
 (onZ:∀s j,Z (mark s j)=Packet.axis (eC s))
 (diag:∀s,V s p (eB p)=1)
 (other:∀s i,i≠p→∀j,V s i (eB j)=if j=i then 1 else 0)
 (actual:∀s i,Packet.box (Packet.axis g) (V s i) (Z (mark s i))∈
   (incIdeal P Y Z).mulVecLin.range) :
 Function.Surjective (receiverBlock2039 (incIdeal P Y Z) (incIdealTag P) g).mulVec := by
 classical
 let T:=incIdeal P Y Z
 let B:=incCoordinateQ eB
 let C:=incCoordinateQ eC
 have killY:∀v,Matrix.vecMul v B=0→∀w,Packet.box (Packet.axis g) v w∈T.mulVecLin.range:=by
   intro v hv w
   have hb:=box_vecMul_left2039 (Packet.axis g)
     (fun u=>Packet.axis u.val : Matrix {u:Fin b//u∉Set.range eB} (Fin b) ℂ)
     (fun u=>v u.val) w
   rw [incCoordinate_expand eB v hv] at hb
   rw [hb]
   apply Submodule.sum_mem _
   intro u _
   apply Submodule.smul_mem _
   obtain ⟨h,hh⟩:=own u.val u.property
   have he:=incOwnY P Y Z (incPoint P g h) w
   rw [incOwner_incPoint,hh] at he
   exact he
 have killZ:∀w,Matrix.vecMul w C=0→∀v,Packet.box (Packet.axis g) v w∈T.mulVecLin.range:=by
   intro w hw v
   have hb:=box_vecMul_right2039 (Packet.axis g) v
     (fun u=>Packet.axis u.val : Matrix {u:Fin c//u∉Set.range eC} (Fin c) ℂ)
     (fun u=>w u.val)
   rw [incCoordinate_expand eC w hw] at hb
   rw [hb]
   apply Submodule.sum_mem _
   intro u _
   apply Submodule.smul_mem _
   rcases fixed u.val u.property with h|h
   · obtain ⟨j,hj⟩:=h
     have he:=incOwnZ P Y Z (incPoint P g j) v
     rw [incOwner_incPoint,hj] at he
     exact he
   · obtain ⟨i,j,hg,hj⟩:=h
     have he:=incFullBox P Y Z i j ⟨g,hg⟩ v
     change Packet.box (Packet.axis g) v (Z (incPoint P i j))∈T.mulVecLin.range at he
     rwa [hj] at he
 have seatRead(s:Fin ell)(i j:Fin k):(V s * B) i j=V s i (eB j):=
   incCoordinate_read eB (V s i) j
 apply receiver_of_true_seats2039 T (incIdealTag P) g
   (incIdeal_support P Y Z) B C killY killZ (incCoordinate_split eC)
   V (fun s j=>Z (mark s j))
 · intro s j
   rw [onZ]
   exact incCoordinate_axis eC s
 · intro s
   apply incCoordinate_arrow_onto (V s*B) p
   · rw [seatRead]
     exact diag s
   · intro i hi j
     rw [seatRead]
     exact other s i hi j
 · exact actual

#print axioms incCoordinateReceiver
end
end RectangularH3.FA2039S
