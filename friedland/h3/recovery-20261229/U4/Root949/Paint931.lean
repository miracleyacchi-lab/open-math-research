import Labels930
namespace RectangularH3.Join914.Odd
open Backwards107 Backwards107.U1AllOwner Backwards107.U1AllOwner.Pair61 V24Central.Paired70 Outside Outside.Batch Outside.Batch.Atlas Shared155
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9200000
set_option maxRecDepth 96000
variable {a b c r s v p w n : ℕ}
open Block
variable {D:Atlas s v w c r} {m:Fin v} {h:Bool} {S U V K:Fin r} {i:Fin s}
def stamp (A:Layout s a) (B:Layout s b) (j:Fin 3):=unitVec (extra A j) (extra B j)
structure Colors (D:Atlas s v w c r) (m:Fin v) (h:Bool) (S U V K:Fin r) (i:Fin s)
    (A:Layout s a) (B:Layout s b) (f:Point D.z (.inl m)→Fin (a-2*s-4))
    (g:Point D.z (.inl m)→Fin (b-2*s-4)) (W:Fin n→Vec a b) (z:xyLabel a b r→ℂ) : Prop where
  atD:∀ t,readAt z (D.duo m t)=unitVec (pad A t) (pad B t)
  atG:∀ t,readAt z (D.guest (.inl m) t)=unitVec (rest A (f t)) (rest B (g t))
  atU:readAt z U=stamp A B 0
  atV:readAt z V=stamp A B 1
  atK:readAt z K=unitVec (key A i h) (key B i h)
  atS:readAt z S=((stamp A B 0).1+Pi.single (key A i h) 1,(stamp A B 1).2)
  out:∀ t,∃l,readAt z l=W t

theorem cardEq {I:Type} {X Y:Fintype I}:@Fintype.card I X=@Fintype.card I Y:=by
  cases Subsingleton.elim X Y
  rfl
theorem color (pr:Private D m h S U V K i) (A:Layout s a) (B:Layout s b)
    (f:Point D.z (.inl m)→Fin (a-2*s-4)) (g:Point D.z (.inl m)→Fin (b-2*s-4))
    (W:Fin n→Vec a b) (eq:n+(2*s+1)+Atlas.nPoint D.z (.inl m)+reserved h=r):
    ∃ z,Colors D m h S U V K i A B f g W (rewire z S U V K):=by
  let lab:=Sum.elim (used D m) (aux h S U V K)
  let ctrl:Markers s v w c r D m→Vec a b:=Sum.elim (fun t=>unitVec (pad A t) (pad B t))
    (fun t=>unitVec (rest A (f t)) (rest B (g t)))
  let raw:Fin (reserved h)→Vec a b:=fun t=>if t.val=1 then stamp A B 0
    else if t.val=2 then stamp A B 1 else stamp A B 2
  have card:n+Fintype.card (Markers s v w c r D m ⊕ Fin (reserved h))=r:=by
    simp only [Markers,Fintype.card_sum,Fintype.card_option,Slot,Fintype.card_prod,Fintype.card_fin]
    have t:Fintype.card (Point D.z (.inl m))=Atlas.nPoint D.z (.inl m):=by
      exact cardEq
    rw [t];omega
  obtain ⟨z,at',out⟩:=fillAux lab pr.inj card (Sum.elim ctrl raw) W
  have len:3≤reserved h:=by cases h <;> decide
  have so:lab (.inr ⟨0,by omega⟩)=S:=rfl
  have away (t):used D m t≠S:=by
    intro e
    have bad:=pr.inj (show lab (.inl t)=lab (.inr ⟨0,by omega⟩) from e.trans so.symm)
    contradiction
  have u0:readAt z U=stamp A B 0:=at' (.inr ⟨1,by omega⟩)
  have v0:readAt z V=stamp A B 1:=at' (.inr ⟨2,by omega⟩)
  have k0:readAt z K=unitVec (key A i h) (key B i h):=by
    cases h
    · exact at' (.inr ⟨3,by decide⟩)
    rw [pr.k rfl]
    exact at' (.inl (.inl (some (0,i))))
  refine ⟨z,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t
    rw [keep z (D.duo m t) (away (.inl t))]
    exact at' (.inl (.inl t))
  · intro t
    rw [keep z (D.guest (.inl m) t) (away (.inr t))]
    exact at' (.inl (.inr t))
  · exact (keep z _ pr.su.symm).trans u0
  · exact (keep z _ pr.sv.symm).trans v0
  · exact (keep z _ pr.sk.symm).trans k0
  · rw [replaceAt,u0,k0,v0];rfl
  intro j
  obtain ⟨l,ne,e⟩:=out j
  have notS:l≠S:=fun t=>ne ⟨_,so.trans t.symm⟩
  exact ⟨l,(keep z _ notS).trans e⟩
#print axioms color
end
end RectangularH3.Join914.Odd
