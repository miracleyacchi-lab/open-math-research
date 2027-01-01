import U2Split226
open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Split
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 50000
variable {a b c r m:ℕ}
namespace Plan
variable (u:Plan a)

def recv (i g:Fin a):Prop:=g=A i ∨ g=B i
def runs (p:u.Point):Fin a:=send (u.blk p) (u.tag p)
def intended (x:u.Link) (g:Fin a):Prop:=
  if x.2.2 then g=u.pick x.1 x.2.1 else recv x.1 g
def usable (g:Fin a) (p:u.Point):Prop:=
  (∀x,p=u.head x→g=x.1 ∨ u.intended x g) ∧
  (∀x,p=u.tail x→g=u.blk p ∨ g=u.runs p)
def live (g:Fin a) (p:u.Point):Prop:=
  (∀x,p=u.head x→x.2.2=false ∧ recv x.1 g) ∧
  (∀x,p=u.tail x→g=u.runs p)

theorem avoid (x:u.Link):
    u.runs (u.tail x)≠x.1 ∧ ¬recv x.1 (u.runs (u.tail x)):=by
  rcases x with ⟨i,j,_|_⟩ <;>
    obtain ⟨_,_,_,_,_,_,_,_,f₁,f₂,f₃,g₁,g₂,g₃,h₁,h₂,h₃⟩:=routes u.lo u.hi i
  · exact ⟨f₁,fun e=>e.elim f₂ f₃⟩
  rw [tail]
  split
  · exact ⟨g₁,fun e=>e.elim g₂ g₃⟩
  exact ⟨h₁,fun e=>e.elim h₂ h₃⟩

theorem other (x:u.Link):¬u.intended x (u.blk (u.tail x)):=by
  rcases x with ⟨i,j,_|_⟩ <;>obtain ⟨_,an,_,bn,d,_⟩:=routes u.lo u.hi i
  · exact fun e=>(show recv i (next59 i) from e).elim (Ne.symm an) (Ne.symm bn)
  change u.blk (u.tail ⟨i,j,true⟩)≠u.pick i j
  rw [tail,pick]
  split
  · exact Ne.symm d
  exact d

theorem stop (g:Fin a) (x:u.Link) (h:u.usable g (u.head x)) (t:u.usable g (u.tail x)):False:=by
  have r:=h.1 x rfl
  rcases t.2 x rfl with e|e
  · rw [e] at r
    exact r.elim (u.dist x).1 (u.other x)
  rw [e] at r
  have v:=u.avoid x
  rcases r with w|w
  · exact v.1 w
  apply v.2
  unfold intended at w
  split at w
  · rw [w,pick]
    split
    · exact .inr rfl
    exact .inl rfl
  exact w

theorem sep {g:Fin a} {p q:u.Point} (v:u.usable g p) (w:u.usable g q)
    (h:u.label p=u.label q):p=q:=u.unique (u.usable g) (u.stop g) v w h

theorem allLive {g:Fin a} {p:u.Point} (w:u.live g p):u.usable g p:=by
  refine ⟨fun x h=>Or.inr ?_,fun x h=>Or.inr (w.2 x h)⟩
  obtain ⟨s,d⟩:=w.1 x h
  simpa [intended,s] using d

theorem remote {g i:Fin a} (t:Fin (u.h i)) (d:recv i g) {p:u.Point}
    (w:u.live g p):u.label p≠u.R i t:=by
  let x:u.Link:=⟨i,t,true⟩
  change u.label p≠u.head x
  intro e
  unfold label at e
  split at e
  · rename_i h
    have z:u.tail x=p:=by rw [←u.hinj e];exact h.choose_spec
    have y:=w.2 x z.symm
    rw [←z] at y
    apply (u.avoid x).2
    rw [←y]
    exact d
  exact Bool.noConfusion (w.1 x e).1

#print axioms sep
#print axioms remote
end Plan
end
end RectangularH3.U2Jan.Split
