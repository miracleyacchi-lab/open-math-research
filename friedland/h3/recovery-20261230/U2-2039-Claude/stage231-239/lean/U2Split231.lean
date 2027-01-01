import U2Split230
open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Split
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 50000
variable {a b c r m:ℕ}
namespace Plan
variable (u:Plan a)
def out (g i:Fin a):Prop:=i≠g ∧ next59 i≠g
def marked (x:u.Point):Prop:=u.tag x=2 ∨ u.tag x=1 ∧ u.num x<u.h (u.blk x)
def idle (g:Fin a) (x:u.Point):Prop:=u.tag x≠2 ∧ 3*u.D≤u.num x ∧ u.runs x≠g

include u in
theorem outside {i g:Fin a} (h:recv i g):out g i:=by
  obtain ⟨aa,an,bb,bn,_⟩:=routes u.lo u.hi i
  rcases h with rfl|rfl
  · exact ⟨Ne.symm aa,Ne.symm an⟩
  exact ⟨Ne.symm bb,Ne.symm bn⟩

theorem direct {i g:Fin a} {t:Fin 3} (h:send i t=g):recv i g:=by
  rw [←h,send]
  split
  · exact .inr rfl
  exact .inl rfl

theorem clean (g:Fin a) (x:u.Point) (h:u.idle g x):¬u.marked x:=by
  have t:=u.last (u.blk x)
  unfold marked
  obtain ⟨a,b,_⟩:=h
  omega

theorem plain (i:Fin a) (t:Fin 3) (ht:t≠2) {g:Fin a} (w:send i t=g)
    (j:Fin (u.n i t)):
    ¬u.marked (u.pivot i t j) ∧ ¬u.idle g (u.pivot i t j):=by
  have f:=u.info i t j
  have z:=u.last i
  unfold marked idle
  rw [f.1,f.2.1,f.2.2]
  split
  · omega
  rename_i h
  have e:u.runs (u.pivot i t j)=g:=by rw [pivot,dif_neg h];exact w
  omega

def entry (i:Fin a) (t:Fin 3):Fin (u.n i t)↪u.Point:=
  ⟨u.pivot i t,by
    intro j k e
    have v:=congrArg u.num e
    rw [(u.info _ _ _).2.1,(u.info _ _ _).2.1] at v
    exact Fin.ext v⟩

theorem merge231 {X Y Z:Type} {f:X→Z} {k:Y→Z} (h:Function.Injective f) (e:Function.Injective k)
    (d:∀x y,f x≠k y):Function.Injective (Sum.elim f k):=by
  rintro (x|x) (y|y) eq
  · exact congrArg Sum.inl (h eq)
  · exact (d x y eq).elim
  · exact (d y x eq.symm).elim
  exact congrArg Sum.inr (e eq)

def house (g:Fin a):Fin (u.M g)↪u.Point:=
  (Fintype.equivOfCardEq (show Fintype.card (Fin (u.M g))=Fintype.card (u.Row g)
    by rw [Fintype.card_fin,u.row])).toEmbedding.trans
    ⟨fun j=>⟨g,j⟩,by intro j k h;simpa using h⟩

def kill (g:Fin a):Fin (u.M g)↪u.Point:=
  ⟨u.label ∘ u.house g,by
    intro i j e
    apply (u.house g).injective
    exact u.sep (g:=g) (u.rowOk (u.house g i)) (u.rowOk (u.house g j)) e⟩

theorem basis (g:Fin a) (i:Fin (u.M g)):At218 u.blk u.frame g (u.kill g i):=u.own (u.house g i)

#print axioms plain
#print axioms basis
end Plan
end
end RectangularH3.U2Jan.Split
