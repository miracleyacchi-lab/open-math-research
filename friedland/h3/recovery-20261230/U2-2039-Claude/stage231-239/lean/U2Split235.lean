import U2Split234
import U2Split233
open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Split
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 50000
variable {a b c r m:ℕ}
namespace Plan
variable (u:Plan a)
open scoped Classical
variable {i j g:Fin a} {s:ℕ}

def xL (i:Fin a) (x:Fin (u.h i-u.v i)):Fin (u.h i):=⟨u.v i+x.val,by omega⟩
def xR (j:Fin a) (x:Fin (u.v j)):Fin (u.h j):=Fin.castLE (u.first j) x

abbrev Tokens (i j g:Fin a):=Sky g ⊕ Fin (u.h i-u.v i) ⊕ Fin (u.v j)
def numT (i j g:Fin a):ℕ:=Fintype.card (Sky g)+(u.h i-u.v i)+u.v j

def tok (i j g:Fin a):Extra91 (u.numT i j g) 0 ≃ u.Tokens i j g:=
  (Equiv.sumEmpty (Fin (u.numT i j g)) (Fin 0)).trans
    (Fintype.equivOfCardEq (by
      rw [Fintype.card_fin]
      unfold Tokens
      rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
      unfold numT
      omega))
def mark (i j g:Fin a):u.Tokens i j g→u.Point:=
  Sum.elim (fun x=>u.star x.val) (Sum.elim (fun x=>u.R i (u.xL i x)) (fun y=>u.R j (u.xR j y)))

theorem distinct (g:Fin a) (ne:i≠j):Function.Injective (u.mark i j g):=by
  unfold mark
  refine merge231 ?_ (merge231 ?_ ?_ ?_) ?_
  · intro x y e
    exact Subtype.ext (congrArg u.blk e)
  · intro x y e
    have h:u.v i+x.val=u.v i+y.val:=congrArg u.num e
    exact Fin.ext (Nat.add_left_cancel h)
  · intro x y e
    exact Fin.ext (congrArg u.num e)
  · intro x y e
    exact ne (congrArg u.blk e)
  rintro x (y|y) e <;>exact (by decide : (2:Fin 3)≠1) (congrArg u.tag e)

def marks (g:Fin a) (ne:i≠j):Extra91 (u.numT i j g) 0↪u.Point:=
  (u.tok i j g).toEmbedding.trans ⟨_,u.distinct g ne⟩

theorem toL (x:Fin (u.h i-u.v i)) (w:send i 0=g):u.pick i (u.xL i x)=g:=by
  have h:¬(u.xL i x).val<u.v i:=by unfold xL;simp
  rw [pick,if_neg h]
  exact w
theorem toR (x:Fin (u.v j)) (v:send j 1=g):u.pick j (u.xR j x)=g:=by
  rw [pick,if_pos (show (u.xR j x).val<u.v j from x.isLt)]
  exact v

theorem markedAt (w:send i 0=g) (v:send j 1=g) (x:u.Tokens i j g):
    out g (u.blk (u.mark i j g x)) ∧ u.marked (u.mark i j g x) ∧
      u.usable g (u.mark i j g x) ∧ u.label (u.mark i j g x)=u.mark i j g x:=by
  rcases x with x|x|x
  · exact ⟨x.property,.inl rfl,(u.single x.val).2.2 g,(u.single x.val).1⟩
  · exact ⟨u.outside (direct w),.inr ⟨rfl,(u.xL i x).isLt⟩,
      u.pickOk _ (u.toL x w),u.keep ⟨i,u.xL i x,true⟩⟩
  exact ⟨u.outside (direct v),.inr ⟨rfl,(u.xR j x).isLt⟩,
      u.pickOk _ (u.toR x v),u.keep ⟨j,u.xR j x,true⟩⟩

theorem nodes (w:send i 0=g) (v:send j 1=g) (ne:i≠j):Nodes u g (u.marks g ne) (u.station g):=by
  have z (x:Extra91 (u.numT i j g) 0):=u.markedAt w v (u.tok i j g x)
  exact ⟨fun x=>(z x).1,fun x=>(z x).2.1,fun x=>(z x).2.2.1,fun x=>(z x).2.2.2,
    fun x=>x.property.1,fun x=>x.property.2⟩

#print axioms nodes
end Plan
end
end RectangularH3.U2Jan.Split
