import U2Split235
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

def origin (g:Fin a) (ne:i≠j) (x:Extra91 (u.numT i j g) 0):u.Point:=
  u.star (u.blk (u.marks g ne x))

theorem pay (l:Fin (u.h i)) (dest:u.pick i l=g):
    Token220 u.blk A B u.pt u.p u.q u.toG u.tag u.frame g (u.star i) (u.R i l):=by
  have d:recv i g:=by
    rw [←dest,pick]
    split
    · exact .inr rfl
    exact .inl rfl
  refine .inr ⟨⟨u.star i,l⟩,u.L i l,?_,rfl,d,rfl,rfl,(u.pair i l).1,(u.pair i l).2⟩
  exact dest

theorem star220 (w:send i 0=g) (v:send j 1=g) (ne:i≠j) (m:ℕ):
    Star220 u.blk next59 A B u.tag u.pt u.p u.q u.toG u.frame g m (u.origin g ne) (u.marks g ne):=by
  have z:=u.nodes w v ne
  refine ⟨fun _=>rfl,fun x=>z.pos x,?_,?_⟩
  · rintro (x|x) (y|y) _ <;> first|rfl|exact Fin.elim0 x|exact Fin.elim0 y
  intro x
  change Token220 u.blk A B u.pt u.p u.q u.toG u.tag u.frame g
    (u.star (u.blk (u.mark i j g (u.tok i j g x)))) (u.mark i j g (u.tok i j g x))
  rcases u.tok i j g x with k|k|k
  · exact .inl (u.single k.val).2.1
  · exact u.pay _ (u.toL k w)
  exact u.pay _ (u.toR k v)

theorem local221 (w:send i 0=g) (v:send j 1=g) (ne:i≠j) (m:ℕ):
    Local221 u.blk next59 A B u.tag u.pt u.p u.q u.toG u.frame g
      (u.atPos i 0) (u.atPos j 1) (u.start i 0 (by decide)) (u.start j 1 (by decide))
      m (u.origin g ne) (u.marks g ne) (u.ord g) (u.station g) (u.room g):=by
  refine ⟨u.side i 0 (by decide) w,u.side j 1 (by decide) v,?_,u.star220 w v ne m,?_,?_,
    fun x=>x.property.2.1,fun x=>x.property.1,fun _ _ h=>(Finset.mem_filter.mp h).2⟩
  · exact fun _ _ h=>ne (congrArg u.blk h)
  · intro x y e
    exact y.property.2.2 ((congrArg u.runs e).trans w)
  intro x y e
  exact y.property.2.2 ((congrArg u.runs e).trans v)

#print axioms local221
end Plan
end
end RectangularH3.U2Jan.Split
