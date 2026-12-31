import FAV24IncidenceSupportV2_2039
import FAV24ReceiverRank2039
open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section
variable {a b c r:Nat} (P:IncPlan a b r)

private theorem incColMem {I J:Type*} [Fintype J] (T:Matrix I J ℂ) (j:J) :
 (fun i=>T i j)∈T.mulVecLin.range := by
 classical
 refine ⟨Pi.single j 1,?_⟩
 ext i
 simp [Matrix.mulVec]

theorem incOwnY (Y:Fin r→Fin b→ℂ) (Z:Fin r→Fin c→ℂ)
 (t:Fin r) (w:Fin c→ℂ) :
 Packet.box (Packet.axis (incOwner P t)) (Y t) w∈(incIdeal P Y Z).mulVecLin.range := by
 classical
 let T:=incIdeal P Y Z
 have hsum:Packet.box (Packet.axis (incOwner P t)) (Y t) w=
    ∑ k:Fin c,w k • (fun i=>T i (.inl (.inl (t,.inr (.inr k))))) := by
   ext i
   rcases i with ⟨i,j,k⟩
   simp only [Packet.box,Packet.axis,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
   change (if incOwner P t=i then 1 else 0)*(Y t j*w k)=
      ∑x,w x*(if x=k then (if i=incOwner P t then 1 else 0)*Y t j else 0)
   by_cases h:i=incOwner P t
   · simp [h,mul_comm]
   · simp [h,Ne.symm h]
 rw [hsum]
 exact Submodule.sum_mem _ (fun j _=>Submodule.smul_mem _ _ (incColMem T _))

theorem incOwnZ (Y:Fin r→Fin b→ℂ) (Z:Fin r→Fin c→ℂ)
 (t:Fin r) (v:Fin b→ℂ) :
 Packet.box (Packet.axis (incOwner P t)) v (Z t)∈(incIdeal P Y Z).mulVecLin.range := by
 classical
 let T:=incIdeal P Y Z
 have hsum:Packet.box (Packet.axis (incOwner P t)) v (Z t)=
    ∑ j:Fin b,v j • (fun i=>T i (.inl (.inl (t,.inr (.inl j))))) := by
   ext i
   rcases i with ⟨i,j,k⟩
   simp only [Packet.box,Packet.axis,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
   change (if incOwner P t=i then 1 else 0)*(v j*Z t k)=
      ∑x,v x*(if x=j then (if i=incOwner P t then 1 else 0)*Z t k else 0)
   by_cases h:i=incOwner P t
   · simp [h]
   · simp [h,Ne.symm h]
 rw [hsum]
 exact Submodule.sum_mem _ (fun j _=>Submodule.smul_mem _ _ (incColMem T _))

theorem incOrdinary (Y:Fin r→Fin b→ℂ) (Z:Fin r→Fin c→ℂ) (t:Fin r) (g:Fin a) :
 Packet.box (Packet.axis g) (Y t) (Z t)∈(incIdeal P Y Z).mulVecLin.range := by
 classical
 let T:=incIdeal P Y Z
 have he:Packet.box (Packet.axis g) (Y t) (Z t)=fun i=>T i (.inl (.inl (t,.inl g))) := by
   ext i
   rcases i with ⟨i,j,k⟩
   change (if g=i then 1 else 0)*(Y t j*Z t k)=
      (if g=i then Y t j*Z t k else 0)
   split <;> simp
 rw [he]
 exact incColMem T _

theorem incFullBox (Y:Fin r→Fin b→ℂ) (Z:Fin r→Fin c→ℂ)
 (i:Fin a) (j:Fin (P.M i)) (g:{g:Fin a//g∈P.full i}) (v:Fin b→ℂ) :
 Packet.box (Packet.axis g.val) v (Z (incPoint P i j))∈(incIdeal P Y Z).mulVecLin.range := by
 classical
 let T:=incIdeal P Y Z
 have he:Packet.box (Packet.axis g.val) v (Z (incPoint P i j))=
   ∑k:Fin b,v k • (fun t=>T t (.inl (.inr ⟨i,j,⟨g,k⟩⟩))) := by
   ext t
   rcases t with ⟨u,k,w⟩
   simp only [Packet.box,Packet.axis,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
   change (if g.val=u then 1 else 0)*(v k*Z (incPoint P i j) w)=
     ∑x:Fin b,v x*(if u=g.val ∧ k=x then Z (incPoint P i j) w else 0)
   by_cases h:u=g.val
   · subst u
     simp only [if_pos rfl,true_and,one_mul]
     rw [Finset.sum_eq_single k]
     · simp
     · intro x _ hx
       simp [Ne.symm hx]
     · simp
   · simp [h,Ne.symm h]
 rw [he]
 exact Submodule.sum_mem _ (fun k _=>Submodule.smul_mem _ _ (incColMem T _))

#print axioms incOwnY
#print axioms incOwnZ
#print axioms incOrdinary
#print axioms incFullBox
end
end RectangularH3.FA2039S
