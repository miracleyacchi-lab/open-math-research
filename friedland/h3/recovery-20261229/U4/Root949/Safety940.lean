import Couple939
namespace RectangularH3.Join914.Shift
open Backwards107 Backwards107.U1AllOwner Backwards107.U1AllOwner.Pair61 V24Central.Paired70 Outside Outside.Batch Outside.Batch.Atlas MvPolynomial _root_.RectangularH3.Join914.Odd
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 13700000
set_option maxRecDepth 128000
variable {a b c r s v w p:ℕ} (B:Shift a b c r s v w)
theorem third (hv:3≤v) (l m:Fin v):∃ t:Fin v,t≠l ∧ t≠m:=by
  by_cases a:l.val≠0 ∧ m.val≠0
  · exact ⟨⟨0,by omega⟩,by simp only [Ne,Fin.ext_iff];omega⟩
  by_cases b:l.val≠1 ∧ m.val≠1
  · exact ⟨⟨1,by omega⟩,by simp only [Ne,Fin.ext_iff];omega⟩
  exact ⟨⟨2,by omega⟩,by simp only [Ne,Fin.ext_iff];omega⟩
theorem farHub {l m:Fin v} (ne:l≠m):Far B.D l (B.D.hub m):=by
  constructor
  · rintro (_|⟨k,i⟩) <;>simp [Atlas.duo,Atlas.hub,Atlas.seat,Atlas.point,ne]
  intro t
  simp [Atlas.guest,Atlas.point,Atlas.hub]
theorem farPoint {d:Fin c} {l:Fin v} (i:Fin s)
    (out:∀ k:Fin 2,B.D.base ⟨.inl l,k⟩≠d) (no:∀ j,B.D.z d j≠some (.inl l)):
    Far B.D l (B.D.point d i):=by
  constructor
  · rintro (_|⟨k,t⟩) e
    · cases B.D.idx.injective e
    exact out k (Prod.mk.inj (Sum.inl.inj (B.D.idx.injective e))).1
  rintro ⟨_,⟨⟨u,j,k⟩,_,h⟩,rfl⟩ e
  have eq:u=d:=(Prod.mk.inj (Sum.inl.inj (B.D.idx.injective e))).1
  subst u
  exact no (max j k) h.symm

theorem outCrew {d:Fin c} {l:Fin v} (no:d∉B.G.crew (B.home l)):
    ∀ j,B.D.z d j≠some (.inl l):=by
  intro j e
  have h:B.G.rt d j.val=B.home l:=B.trace d j _ e
  have u:=B.G.source d j.val (j.isLt.trans_le (B.sk d))
  rw [h] at u
  exact no u

theorem pairedSur {l m:Fin v} (ne:l≠m) (atM:m=B.buddy l)
    (hi:B.G.paired (B.home m)=1) (fr:balance a b r s p) (hv:3≤v)
    (tl:Atlas.nArc B.D.z (.inl l)=p) (th:Atlas.nArc B.D.z (.inl m)=p)
    (tag:B.G.single (B.G.tag (B.home m)))
    (no:∀ j,B.D.z (B.G.tag (B.home m)) j≠some (.inl m)):
    ∃ z:xyLabel a b r→ℂ,Function.Surjective (B.joined z l m).mulVec:=by
  let d:=B.G.tag (B.home m)
  have t:=B.sz
  let i:Fin s:=⟨0,by omega⟩
  let j:Fin s:=⟨1,by omega⟩
  obtain ⟨o,lo,mo⟩:=third hv l m
  have follow:B.G.mate (B.home l)=B.home m:=(B.follow l).trans (congrArg B.home atM.symm)
  have paid:B.G.paired (B.G.mate (B.home l))=1:=by rw [follow];exact hi
  have miss {h:Fin v} (k:Fin 2):B.D.base ⟨.inl h,k⟩≠d:=by
    intro e
    exact B.other h k (e.symm ▸ tag)
  have free:B.home m∉B.G.crew (B.home l):=by
    intro e;exact (B.G.far _ paid _ (.inr e)).1 follow.symm
  have free':d∉B.G.crew (B.home l):=by
    intro e
    exact (B.G.far _ paid _ (.inr e)).2.1 (congrArg B.G.tag follow.symm)
  have away (k:Fin 2):B.D.base ⟨.inl l,k⟩≠B.home m:=by
    intro e;exact ne (Sum.inl.inj (congrArg Sigma.fst (B.D.base.injective e)))
  have uv:B.D.point d i≠B.D.point d j:=by
    intro e
    have k:i=j:=(Prod.mk.inj (Sum.inl.inj (B.D.idx.injective e))).2
    exact Nat.zero_ne_one (congrArg Fin.val k)
  have dk (x:Fin s):B.D.point d x≠B.D.point (B.home m) i:=by
    intro e
    exact (miss (h:=m) 0) (Prod.mk.inj (Sum.inl.inj (B.D.idx.injective e))).1.symm
  have uq:B.G.u (B.home l)=B.D.point d i:=by rw [Mixed912.u,follow,B.point];rfl
  have vq:B.G.v (B.home l)=B.D.point d j:=by rw [Mixed912.v,follow,B.point];rfl
  apply B.joinSur ne atM hi fr tl th (S:=B.D.hub o) (K:=B.D.point (B.home m) i) (i:=i)
  · rw [uq,vq]
    exact ⟨fun e=>by contradiction,fun _=>B.farPoint _ away (B.outCrew free),
      by simp [Atlas.point,Atlas.hub],by simp [Atlas.point,Atlas.hub],by simp [Atlas.point,Atlas.hub],
      uv,dk _,dk _,B.farHub lo.symm,B.farPoint _ miss (B.outCrew free'),B.farPoint _ miss (B.outCrew free')⟩
  rw [uq,vq]
  exact ⟨fun _=>rfl,fun e=>by contradiction,
    by simp [Atlas.point,Atlas.hub],by simp [Atlas.point,Atlas.hub],by simp [Atlas.point,Atlas.hub],
    uv,dk _,dk _,B.farHub mo.symm,B.farPoint _ miss no,B.farPoint _ miss no⟩
#print axioms pairedSur
end
end RectangularH3.Join914.Shift
