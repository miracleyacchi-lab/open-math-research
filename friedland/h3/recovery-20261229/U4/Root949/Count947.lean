import Board946
namespace RectangularH3.Join914
open Backwards107 Backwards107.U1AllOwner Backwards107.U1AllOwner.Pair61 V24Central.Paired70 Outside.Batch
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 14700000
set_option maxRecDepth 102000
variable {a b c r s v p:ℕ}
namespace Parcel
variable (P:Parcel a b c r s v p)
theorem payRow (d:Fin c) (h:Fin v) :
    2*fee (P.board d) (.inl h)=
    if P.G.paired (P.startP h)=1 ∧ d=P.G.tag (P.startP h) then 0 else
    ∑ j∈(Finset.range s).filter (fun j=>P.G.rt d j=P.startP h),2*j:=by
  split
  next stop=>
    unfold fee
    simp [P.hit_iff,stop]
  next ok=>
    rw [Finset.sum_filter,←Fin.sum_univ_eq_sum_range (fun j=>if P.G.rt d j=P.startP h then 2*j else 0) s]
    unfold fee
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h0:P.G.rt d i.val=P.startP h <;> simp [P.hit_iff,h0,ok]
theorem arcTotal : P.shift.counts p:=by
  intro h
  change Atlas.nArc P.board (.inl h)=
    if P.G.paired (P.startP h)=1 ∨ P.G.paired (P.G.mate (P.startP h))=1 then 2*(p-1) else 2*p
  unfold Atlas.nArc
  rw [arcCount,Finset.mul_sum,←P.fixed (P.startP h) h.isLt]
  simp_rw [P.payRow]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro d _ no
  split
  · rfl
  apply Finset.sum_eq_zero
  intro j hj
  obtain ⟨l,e⟩:=Finset.mem_filter.mp hj
  have k:=P.G.source d j ((Finset.mem_range.mp l).trans_le (P.sk d))
  rw [e] at k
  exact (no k).elim

include P
theorem cost:Odd.balance a b r s (2*(p-1)):=by
  have q:=P.bal
  unfold Mix942.balance at q
  dsimp only at q
  obtain ⟨_,_,ha,u,e,w,f⟩:=q
  unfold Mix918.frame at f
  dsimp only at f
  obtain ⟨lo,_,_,_,ab,_,vol,gap,room,_⟩:=f
  exact ⟨lo,ha,ab,vol,gap,room,u,e,w⟩
theorem grid:GridSpan a b c r:=by
  apply P.shift.grid P.fr P.cost P.bal.1 P.arcTotal
  intro h pay
  change P.G.paired (P.startP h)=1 at pay
  refine ⟨P.tag (P.startP h) h.isLt pay,?_⟩
  intro j e
  have hit:some (.inl h)=P.board (P.G.tag (P.startP h)) j:=e.symm
  exact ((P.hit_iff _ _ _).mp hit).2 ⟨pay,rfl⟩
end Parcel
theorem fromOdd {z y:ℕ} (cert:Mix942.check a b c r s v p z y=true):GridSpan a b c r:=by
  obtain ⟨P⟩:=supply944 cert
  exact P.grid
#print axioms fromOdd
end
end RectangularH3.Join914
