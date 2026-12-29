import Base921
namespace RectangularH3.Join914.Packet
open Backwards107 Backwards107.U1AllOwner Backwards107.U1AllOwner.Pair61 V24Central.Paired70 Outside.Batch
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 96000
variable {a b c r s v p:ℕ} (P:Packet a b c r s v p)
def board : Board c s (Zone v (c-2*v)) :=
  fun d j=>if h:(P.G.rt d j.val).val<v then some (.inl ⟨_,h⟩) else none

theorem trace (d:Fin c) (j:Fin s) (x:Zone v (c-2*v))
    (e:P.board d j=some x):P.G.rt d j.val=P.base ⟨x,start x⟩:=by
  unfold board at e
  split at e
  · cases Option.some.inj e
    exact Fin.ext rfl
  contradiction
theorem hit_iff (d:Fin c) (j:Fin s) (h:Fin v):
    some (.inl h)=P.board d j ↔ P.G.rt d j.val=P.startP h:=by
  constructor
  · exact fun e=>P.trace d j _ e.symm
  intro e
  simp [board,e,startP,h.isLt]
theorem independent (d:Fin c):fee (P.board d) (P.base.symm d).1=0:=by
  obtain ⟨⟨x,k⟩,w⟩:=P.base.surjective d
  have ht:(P.base.symm d).1=x:=by rw [←w,Equiv.symm_apply_apply]
  rw [ht]
  apply Finset.sum_eq_zero
  intro i _
  apply if_neg
  intro e
  cases x with
  | inr t =>
    unfold board at e
    split at e <;> cases e
  | inl h =>
    have g:=(P.hit_iff d i h).mp e
    have lt:=i.isLt.trans_le (P.sk d)
    change (if k.val=0 then P.startP h else P.endP h)=d at w
    split at w
    · have m:=P.G.source d i.val lt
      rw [g,w] at m
      exact (P.G.apart d).1 m
    have m:=(P.fresh d i.val lt).2.2.2 i.isLt
    rw [g] at m
    apply m h.isLt
    rw [←w]
    rfl

def atlas:Atlas s v (c-2*v) c r:=⟨P.base,P.idx,P.board,P.independent⟩
def blend : Blend a b c r s v (c-2*v) where
  G:=P.G
  D:=P.atlas
  sz:=P.fr.1
  sk:=P.sk
  point:=fun _ _=>rfl
  extra:=by
    intro h
    change P.G.origin (P.G.mark (P.rawLabel (.inr h)))=P.endP h ∧
      P.G.index (P.G.mark (P.rawLabel (.inr h)))=s
    unfold Mixed912.origin fullBase Mixed912.index
    rw [Equiv.symm_apply_apply]
    exact ⟨rfl,rfl⟩
  same:=by
    intro h k
    rw [P.single]
    change 2*v≤2*v+h.val
    omega
  other:=by
    intro h k
    rw [P.single]
    change ¬2*v≤(if k.val=0 then P.startP h else P.endP h).val
    split <;> simp only [startP,endP] <;> omega
  next:=P.next
  paid:=P.paid
  dummy:=by
    intro d j l u
    rw [P.single]
    have t:=(P.fresh d j u).2.2.1 l
    omega
  trace:=P.trace
#print axioms blend
end
end RectangularH3.Join914.Packet
