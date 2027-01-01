import U2Split237
import U2Split244
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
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

structure Small (u:Plan a) (b c r:ℕ) (i j g:Fin a) (K m:ℕ):Prop where
  first:send i 0=g
  second:send j 1=g
  diff:i≠j
  len:b=u.M g+K
  height:c=u.M g+u.M (prev59 g)+(m+2)
  hd:u.h i+2≤m+2
  he:u.h j+2≤m+2
  hp:3*(m+2)≤u.n i 0
  hq:3*(m+2)≤u.n j 1
  low:a+2*u.D+6*(m+2)≤K
  vol:K*(m+2)+(u.M g+u.M (prev59 g))+u.v i≤
    r+u.n i 0*u.h i+u.h i+u.n j 1*u.h j+u.v j
  space:∀k t,t≠2→ r+(a+2*u.D)≤(u.n k t-3*u.D)*(m+2)

theorem ready245 {K:ℕ} (size:Fintype.card u.Point=r) (h:Small u b c r i j g K m):
    Ready204 b c u.blk next59 A B u.tag u.pt u.p u.q u.toG (Slot218.vec ∘ u.frame) g:=by
  have loc:=u.local221 h.first h.second h.diff m
  have nd:=u.nodes h.first h.second h.diff
  have z:=u.locate nd h.first h.second h.diff
  have hp:=h.hp
  have hq:=h.hq
  have hd:=h.hd
  have he:=h.he
  have cnt:u.numT i j g≤a+2*u.D:=by
    have :=skyLe g
    have :=u.last i
    have :=u.last j
    have :=u.first j
    unfold numT
    omega
  refine loc.ready _ z h.len (by rw [u.dropped];exact h.height)
    (u.basis g) (by omega) (by omega) ?_
  refine Tight.ample244 _ hp hq hd he (by have:=h.low;omega) ?_ ?_
  · have pt:=u.points h.first h.second
    have vol:=h.vol
    have fst:=u.first i
    unfold numT
    rw [Nat.mul_succ (u.n i 0),Nat.mul_succ (u.n j 1)]
    omega
  intro x
  have w:=u.ordLe g
  have p:=h.space (u.blk x.val) (u.tag x.val) x.property.2.1
  have q:=Nat.mul_le_mul_right (m+2) (u.roomSize g x)
  exact le_trans (Nat.add_le_add (w.trans size.le) cnt) (p.trans q)

theorem grid245 (size:Fintype.card u.Point=r)
    (wide:∀g,b+u.h g=u.M g+u.M (next59 g))
    (cell:∀g,∃i j K m,Small u b c r i j g K m):GridSpan a b c r:=by
  obtain ⟨d,h⟩:=(u.table wide).data
  refine finish204 size d h fun g=>?_
  obtain ⟨_,_,_,_,q⟩:=cell g
  exact u.ready245 size q

#print axioms grid245
end Plan
end
end RectangularH3.U2Jan.Split
