import U2Feed
import U2Split213
namespace RectangularH3.U2Jan.Relay.Plan
open Compact Finset Submodule RectangularH3.DuetU2
noncomputable section
set_option maxHeartbeats 9200000
set_option maxRecDepth 34000
set_option Elab.async false
variable {a K l m P h Q h' s z : ℕ} {J : Type} (u : Relay.Plan a) (g : Fin a)

/-- Combinatorial data only. The extra slots are either a single pad
    coordinate or an indexed difference at a marked point. -/
structure Seats (P h Q h' s z : ℕ) (J : Type) where
  e : Fin P ↪ u.Point
  f : Fin Q ↪ u.Point
  d : Fin h ↪ Fin P
  d' : Fin h' ↪ Fin Q
  one : Side209 u.blk next59 A B u.tag u.pt u.p u.q u.toG g e d
  two : Side209 u.blk next59 A B u.tag u.pt u.p u.q u.toG g f d'
  diff : ∀i j,e i≠f j
  mark : Extra91 s z → u.Point
  dest : Extra91 s z ↪ u.Point ⊕ u.Point
  star : ∀i,u.tag (mark i)=2
  safe : ∀i,u.live g (mark i)
  agree : ∀i j,mark i=mark j → Sum.isLeft i=Sum.isLeft j
  mode : ∀i,dest i=.inl (mark i) ∨ ∃k,u.toG k=g ∧ u.pt k=mark i ∧ dest i=.inr (u.p k)
  ord : J ↪ u.Point
  offL : ∀i j,ord j≠e i
  offR : ∀i j,ord j≠f i
  offS : ∀i j,ord j≠mark i
  ext : ∀j,u.live g (ord j)
  slots : J → Finset u.Point
  reach : ∀j,u.tag (ord j)≠2 → ∀ x,x∈slots j →
    u.blk (ord j)=u.blk x ∧ u.tag (ord j)=u.tag x ∧ u.padPoint x

theorem marked_pad {x : u.Point} (hx : u.tag x=2) : u.padPoint x := by
  rcases x with ⟨i,⟨q,_|_⟩|q⟩ <;> simp [tag,padPoint] at *

namespace Seats
variable {u : Relay.Plan a} {g : Fin a} (c : u.Seats g P h Q h' s z J)

include c in
theorem reserve (x : u.Point) (away : u.tag x≠2) :
    ∀ i,c.dest i≠.inl x := by
  intro i
  rcases c.mode i with a|⟨k,_,_,b⟩
  · rw [a];exact fun h => away ((congrArg u.tag (Sum.inl.inj h)).symm.trans (c.star i))
  rw [b];simp

theorem alloc (left : Fin P → Fin K → ℂ) (right : Fin Q → Fin K → ℂ)
    (extra : Extra91 s z → Fin K → ℂ) (y : u.Point → Fin K → ℂ) (R : J → Fin K → ℂ)
    (ok : ∀j,R j∈allowed96 y (c.slots j)) :
    ∃ S H : u.Point → Fin K → ℂ,
      (∀i,u.feed g S H (c.e i)=left i) ∧ (∀i,u.feed g S H (c.f i)=right i) ∧
      (∀i,u.feed g S H (c.mark i)=extra i ∨
        ∃ k,u.toG k=g ∧ u.pt k=c.mark i ∧ u.feed g S H (u.q k)-u.feed g S H (u.p k)=extra i) ∧
      (∀j,R j∈avail201 u.blk u.tag (u.feed g S H) (c.ord j)) := by
  obtain ⟨v,ord,_⟩ := patch106 (V:=fun _ => Fin K → ℂ) c.ord R (fun _ => 0)
  let b := fun x => if u.tag x=2 then v x else y x
  obtain ⟨z0,ze,zf,bak⟩ := fill206 c.e c.f c.diff left right b
  obtain ⟨t,hit,pre⟩ := patch106 (V:=fun _ => Fin K → ℂ) c.dest extra (Sum.elim z0 (fun _ => 0))
  let S := fun x => t (.inl x)
  let H := fun x => t (.inr x)
  have keep (x : u.Point) (hn : u.tag x≠2) : S x=z0 x := pre (.inl x) (c.reserve x hn)
  refine ⟨S,H,fun i=>?_,fun i=>?_,fun i=>?_,fun j=>?_⟩
  · rw [u.kept g S H _ ⟨c.one.clear i,.inr (c.one.send i)⟩,keep _ (c.one.norm i),ze]
  · rw [u.kept g S H _ ⟨c.two.clear i,.inr (c.two.send i)⟩,keep _ (c.two.norm i),zf]
  · have tv := hit i
    rcases c.mode i with a|⟨k,d,p,e⟩
    · rw [a] at tv
      exact .inl ((u.kept g S H _ ⟨c.safe i,.inl (u.marked_pad (c.star i))⟩).trans tv)
    rw [e] at tv
    exact .inr ⟨k,d,p,(u.gap g S H k (p.symm ▸ c.star i) d).trans tv⟩
  by_cases tag : u.tag (c.ord j)=2
  · refine subset_span ⟨c.ord j,⟨rfl,rfl⟩,?_⟩
    have no : ∀i,c.dest i≠.inl (c.ord j) := by
      intro i
      rcases c.mode i with e|⟨k,_,_,e⟩
      · rw [e];exact fun h => c.offS i j (Sum.inl.inj h).symm
      rw [e];simp
    rw [u.kept g S H _ ⟨c.ext j,.inl (u.marked_pad tag)⟩,show S (c.ord j)=z0 (c.ord j) from pre _ no,
      bak _ (fun i => Ne.symm (c.offL i j)) (fun i => Ne.symm (c.offR i j))]
    simp [b,tag,ord]
  have inc : allowed96 y (c.slots j)≤avail201 u.blk u.tag (u.feed g S H) (c.ord j) := by
    apply span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨blk,tt,pad⟩ := c.reach j tag x hx
    have live : u.live g x := by unfold live;rw [←blk];exact c.ext j
    have ne : u.tag x≠2 := fun h => tag (tt.trans h)
    have l (i) : c.e i≠x := by
      intro eq
      obtain ⟨j',ej⟩ := c.one.all i (c.ord j) (eq ▸ blk.symm) (eq ▸ tt.symm)
      exact c.offL _ _ ej.symm
    have r (i) : c.f i≠x := by
      intro eq
      obtain ⟨j',ej⟩ := c.two.all i (c.ord j) (eq ▸ blk.symm) (eq ▸ tt.symm)
      exact c.offR _ _ ej.symm
    refine subset_span ⟨x,⟨blk,tt⟩,?_⟩
    rw [u.kept g S H _ ⟨live,.inl pad⟩,keep _ ne,bak _ l r]
    simp [b,ne]
  exact inc (ok j)

#print axioms alloc
end Seats
end
end RectangularH3.U2Jan.Relay.Plan
