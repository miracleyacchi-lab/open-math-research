import U2Split227
open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Split
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 50000
variable {a b c r m:ℕ}
namespace Plan
variable (u:Plan a)

def pt (k:u.Event):u.Point:=k.1
def p (k:u.Event):u.Point:=u.L k.1.1 k.2
def q (k:u.Event):u.Point:=u.R k.1.1 k.2
def toG (k:u.Event):Fin a:=if u.tag k.1=2 then u.pick k.1.1 k.2 else send k.1.1 (u.tag k.1)

theorem table (size:∀g,b+u.h g=u.M g+u.M (next59 g)):
    Table218 u.blk next59 A B u.tag u.pt u.p u.q u.toG u.frame b:=by
  refine ⟨fun _=>⟨rfl,rfl,rfl,rfl⟩,?_,?_,fun t=>u.cover (u.blk t) (size _)⟩
  · intro k h
    rw [toG,if_neg (show u.tag k.1≠2 from h)]
    rfl
  rintro ⟨x,j⟩
  obtain ⟨pl,qr⟩:=u.pair x.1 j
  refine ⟨_,_,pl,qr,Or.inl ⟨u.tail ⟨x.1,j,false⟩,rfl,u.incoming _⟩,?_⟩
  intro h g ne dg
  change u.tag x=2 at h
  change g≠(if u.tag x=2 then u.pick x.1 j else send x.1 (u.tag x)) at ne
  change g=A x.1 ∨ g=B x.1 at dg
  rw [if_pos h,pick] at ne
  refine Or.inl ⟨u.tail ⟨x.1,j,true⟩,?_,u.incoming _⟩
  rw [tail]
  split
  · rename_i lt
    rw [if_pos lt] at ne
    exact (dg.resolve_right ne).symm
  rename_i ge
  rw [if_neg ge] at ne
  exact (dg.resolve_left ne).symm

theorem whole (i:Fin a) (t:Fin 3):entire208 u.blk u.tag (u.atPos i t):=by
  rintro j ⟨k,s,x⟩ h v
  change i=k at h
  change t=s at v
  subst k s
  exact ⟨x,rfl⟩

theorem side (i:Fin a) (t:Fin 3) (ht:t≠2) {g:Fin a} (w:send i t=g):
    Side209 u.blk next59 A B u.tag u.pt u.p u.q u.toG g (u.atPos i t) (u.start i t ht):=by
  refine ⟨⟨fun _ _=>rfl,fun _ _=>rfl⟩,u.whole i t,fun _=>ht,fun _=>w,?_,?_⟩
  · intro j
    obtain ⟨aa,an,bb,bn,_⟩:=routes u.lo u.hi i
    change i≠g ∧ next59 i≠g
    rw [←w,send]
    split
    · exact ⟨Ne.symm bb,Ne.symm bn⟩
    exact ⟨Ne.symm aa,Ne.symm an⟩
  intro j l
  refine ⟨⟨u.atPos i t l,j⟩,rfl,?_,?_⟩
  · change (if t=2 then u.pick i j else send i t)=g
    rwa [if_neg ht]
  fin_cases t
  · exact .inl ⟨rfl,show (1:Fin 3)≠0 by decide⟩
  · exact .inr ⟨rfl,show (0:Fin 3)≠1 by decide⟩
  exact (ht rfl).elim

#print axioms table
#print axioms side
end Plan
end
end RectangularH3.U2Jan.Split
