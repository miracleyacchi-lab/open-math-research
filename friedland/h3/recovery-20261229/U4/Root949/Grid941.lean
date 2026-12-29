import Safety940
namespace RectangularH3.Join914.Shift
open Backwards107 Backwards107.U1AllOwner Backwards107.U1AllOwner.Pair61 V24Central.Paired70 Outside Outside.Batch Outside.Batch.Atlas MvPolynomial _root_.RectangularH3.Join914.Odd
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 13700000
set_option maxRecDepth 128000
variable {a b c r s v w p:ℕ} (B:Shift a b c r s v w)
def counts (p:ℕ):Prop:=∀ l:Fin v,Atlas.nArc B.D.z (.inl l)=
    if B.G.paired (B.home l)=1 ∨ B.G.paired (B.G.mate (B.home l))=1 then 2*(p-1) else 2*p

theorem places {q:Fin c} {i:Fin c} (e:B.group i=.inl q):
    ∃ (l:Fin v) (k:Fin 2),i=B.D.base ⟨.inl l,k⟩ ∧
      (q=B.home l ∨ B.G.paired (B.home l)=1 ∧ q=B.home (B.buddy l)):=by
  obtain ⟨⟨l,k⟩,rfl⟩:=B.D.base.surjective i
  cases l with
  | inl h=>
    have a:=(Sum.inl.inj ((B.together h k).symm.trans e)).symm
    refine ⟨h,k,rfl,?_⟩
    unfold origin Mixed912.block at a
    split at a
    next t=>exact .inr ⟨t,a.trans (B.follow h)⟩
    exact .inl a
  | inr h=>simp [group] at e
theorem offer (fr:Mix918.frame a b c r s v p) (bal:balance a b r s (2*(p-1)))
    (hv:3≤v) (cnt:B.counts p)
    (safe:∀ m,B.G.paired (B.home m)=1 → B.G.single (B.G.tag (B.home m)) ∧
      ∀ j,B.D.z (B.G.tag (B.home m)) j≠some (.inl m)) (l:Fin v):
    ∃ z:xyLabel a b r→ℂ,∀ T:Fin c→Cells a b→ℂ,∃w:J a b c r (PointPair B.G.K)→ℂ,
      ∀ i,B.group i=.inl (B.home l)→(atLayer B.G.chart B.src B.lead z i).mulVec w=T i:=by
  let m:=B.buddy l
  have reduce (i:Fin c) (e:B.group i=.inl (B.home l)):
      ∃ k:Fin 2,i=B.D.base ⟨.inl l,k⟩ ∨
        B.G.paired (B.home m)=1 ∧ i=B.D.base ⟨.inl m,k⟩:=by
    obtain ⟨t,k,rfl,h|⟨a,b⟩⟩:=B.places e
    · rw [B.injHome h];exact ⟨k,.inl rfl⟩
    have z:m=t:=(congrArg B.buddy (B.injHome b)).trans (B.back t)
    rw [z]
    exact ⟨k,.inr ⟨a,rfl⟩⟩
  by_cases high:B.G.paired (B.home m)=1
  · have ne:l≠m:=by
      intro eq
      have h:B.G.mate (B.home m)=B.home m:=by
        rw [←eq,B.follow];exact congrArg B.home eq.symm
      have e:=B.G.solo _ high
      rw [h] at e
      omega
    have low:Atlas.nArc B.D.z (.inl l)=2*(p-1):=by
      rw [cnt l,if_pos (.inr (by rw [B.follow];exact high))]
    have top:Atlas.nArc B.D.z (.inl m)=2*(p-1):=by rw [cnt m,if_pos (.inl high)]
    obtain ⟨z,y⟩:=B.pairedSur ne rfl high bal hv low top (safe m high).1 (safe m high).2
    refine ⟨z,fun T=>?_⟩
    obtain ⟨x,u⟩:=y (Sum.elim (fun i=>T (B.D.base ⟨.inl l,i.1⟩) i.2)
      (fun i=>T (B.D.base ⟨.inl m,i.1⟩) i.2))
    refine ⟨x,fun i h=>?_⟩
    obtain ⟨k,rfl|⟨_,rfl⟩⟩:=reduce i h
    · funext j;exact congrFun u (.inl (k,j))
    funext j;exact congrFun u (.inr (k,j))
  by_cases one:B.G.paired (B.home l)=1
  · refine ⟨0,fun T=>⟨0,fun i e=>?_⟩⟩
    obtain ⟨k,rfl|⟨t,_⟩⟩:=reduce i e
    · rw [B.together] at e
      have f:=Sum.inl.inj e
      rw [origin,Mixed912.block,if_pos one] at f
      have a:=B.G.solo _ one
      rw [f] at a
      omega
    exact (high t).elim
  have size:Atlas.nArc B.D.z (.inl l)=2*p:=by
    rw [cnt l,if_neg]
    rw [B.follow]
    exact not_or.mpr ⟨one,high⟩
  obtain ⟨z,u⟩:=Packet.pairFull B.D l fr size
  have full:Function.Surjective (B.family z l).mulVec:=by
    apply Outside.dualSur
    intro f eq
    apply u
    intro col
    simp only [←B.columns z l _ col]
    exact eq (B.liftColumn col)
  refine ⟨z,fun T=>?_⟩
  obtain ⟨x,hx⟩:=full (fun i=>T (B.D.base ⟨.inl l,i.1⟩) i.2)
  refine ⟨x,fun i e=>?_⟩
  obtain ⟨k,rfl|⟨t,_⟩⟩:=reduce i e
  · funext j;exact congrFun hx (k,j)
  exact (high t).elim

theorem grid (fr:Mix918.frame a b c r s v p) (bal:balance a b r s (2*(p-1)))
    (hv:3≤v) (cnt:B.counts p)
    (safe:∀ m,B.G.paired (B.home m)=1 → B.G.single (B.G.tag (B.home m)) ∧
      ∀ j,B.D.z (B.G.tag (B.home m)) j≠some (.inl m)):GridSpan a b c r:=by
  apply grouped B.G.chart B.src B.lead B.group (fun p=>B.group (B.G.direct p)) B.own B.bound B.move
  rintro (q|q)
  · by_cases hit:∃l,B.home l=q
    · obtain ⟨l,rfl⟩:=hit
      exact B.offer fr bal hv cnt safe l
    refine ⟨0,fun T=>⟨0,fun i h=>?_⟩⟩
    obtain ⟨l,k,_,e|⟨_,e⟩⟩:=B.places h
    · exact (hit ⟨_,e.symm⟩).elim
    exact (hit ⟨_,e.symm⟩).elim
  exact B.singles q
#print axioms grid
end
end RectangularH3.Join914.Shift
