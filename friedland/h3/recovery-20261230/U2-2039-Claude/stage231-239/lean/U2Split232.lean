import U2Split231
open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Split
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 50000
variable {a b c r m:ℕ}
namespace Plan
variable (u:Plan a)
variable {i j g:Fin a} {s:ℕ} {I:Type}
variable {marks:Extra91 s 0↪u.Point} {free:I↪u.Point}

structure Nodes (u:Plan a) (g:Fin a) (marks:Extra91 s 0↪u.Point) (free:I↪u.Point):Prop where
  pos:∀x,out g (u.blk (marks x))
  kind:∀x,u.marked (marks x)
  use:∀x,u.usable g (marks x)
  copy:∀x,u.label (marks x)=marks x
  other:∀x,out g (u.blk (free x))
  rest:∀x,u.idle g (free x)

def key (i j g:Fin a) (marks:Extra91 s 0↪u.Point) (free:I↪u.Point):
    Index212 (u.M g) (u.n i 0) (u.n j 1) s 0 I→u.Point:=
  Sum.elim (u.house g) (Sum.elim (u.entry i 0) (Sum.elim (u.entry j 1) (Sum.elim marks free)))

theorem gap231 (d:Nodes u g marks free) (w:send i 0=g) (v:send j 1=g)
    (ne:i≠j):Function.Injective (u.key i j g marks free):=by
  have hi:out g i:=u.outside (direct w)
  have hj:out g j:=u.outside (direct v)
  have a (x:Fin (u.n i 0)):u.blk (u.entry i 0 x)=i:=(u.info i 0 x).1
  have b (x:Fin (u.n j 1)):u.blk (u.entry j 1 x)=j:=(u.info j 1 x).1
  have c (x:Fin (u.M g)):u.blk (u.house g x)=g:=rfl
  unfold key
  refine merge231 (u.house g).injective (merge231 (u.entry i 0).injective
    (merge231 (u.entry j 1).injective (merge231 marks.injective free.injective ?_) ?_) ?_) ?_
  · intro x y e
    exact u.clean g _ (d.rest y) (e ▸ d.kind x)
  · rintro x (y|y) e
    · exact (u.plain j 1 (by decide) v x).1 ((congrArg u.marked e).mpr (d.kind y))
    exact (u.plain j 1 (by decide) v x).2 ((congrArg (u.idle g) e).mpr (d.rest y))
  · rintro x (y|y|y) e
    · exact ne ((a x).symm.trans ((congrArg u.blk e).trans (b y)))
    · exact (u.plain i 0 (by decide) w x).1 ((congrArg u.marked e).mpr (d.kind y))
    exact (u.plain i 0 (by decide) w x).2 ((congrArg (u.idle g) e).mpr (d.rest y))
  rintro x (y|y|y|y) e
  · exact hi.1 ((a y).symm.trans ((congrArg u.blk e.symm).trans (c x)))
  · exact hj.1 ((b y).symm.trans ((congrArg u.blk e.symm).trans (c x)))
  · exact (d.pos y).1 ((congrArg u.blk e.symm).trans (c x))
  exact (d.other y).1 ((congrArg u.blk e.symm).trans (c x))

theorem licensed (d:Nodes u g marks free) (w:send i 0=g) (v:send j 1=g):
    ∀x,u.usable g (u.key i j g marks free x):=by
  rintro (x|x|x|x|x)
  · exact u.rowOk (u.house g x)
  · exact u.allLive (u.plive i 0 w x)
  · exact u.allLive (u.plive j 1 v x)
  · exact d.use x
  exact (u.spare (d.rest x).2.1).2.2 g

def code (d:Nodes u g marks free) (w:send i 0=g) (v:send j 1=g) (ne:i≠j):
    Index212 (u.M g) (u.n i 0) (u.n j 1) s 0 I↪u.Point:=
  ⟨u.label ∘ u.key i j g marks free,fun {x y} e=>
    u.gap231 d w v ne (u.sep (u.licensed d w v x) (u.licensed d w v y) e)⟩

#print axioms code
end Plan
end
end RectangularH3.U2Jan.Split
