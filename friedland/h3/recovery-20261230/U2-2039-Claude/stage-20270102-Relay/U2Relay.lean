import U2Raw
namespace RectangularH3.U2Jan.Relay
open Interpolate RectangularH3.DuetU2 Finset Compact
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 7500000
set_option maxRecDepth 23000

/-- Signed source pairs and the remaining positions of each group. -/
structure Plan (a : ℕ) where
  lo : 5≤a
  hi : a≤8
  h : Fin a → ℕ
  pad : Fin a → ℕ
  v : Fin a → ℕ
  extra : ∀ i, Fin (pad i) → Fin 3
  room : ∀ i j, h i ≤ pad j
  via : ∀ i, v i ≤ h (A i)

namespace Plan
variable {a b c r : ℕ} (u : Relay.Plan a)
abbrev Row (i : Fin a) := (Fin (u.h i) × Bool) ⊕ Fin (u.pad i)
abbrev Point := Σ i : Fin a, u.Row i
abbrev Link := Σ i : Fin a, Fin (u.h i) × Bool
abbrev Event := Σ x : u.Point, Fin (u.h x.1)
def M (i : Fin a) := 2*u.h i+u.pad i
def blk (x : u.Point) := x.1
def tag (x : u.Point) : Fin 3 :=
  Sum.elim (fun z => if z.2 then 1 else 0) (u.extra x.1) x.2

def L (i : Fin a) (j : Fin (u.h i)) : u.Point := ⟨i,.inl (j,false)⟩
def R (i : Fin a) (j : Fin (u.h i)) : u.Point := ⟨i,.inl (j,true)⟩
def F (g : Fin a) {i : Fin a} (j : Fin (u.h i)) : u.Point := ⟨g,.inr (Fin.castLE (u.room i g) j)⟩
def pt (k : u.Event) := k.1
def p (k : u.Event) := u.L k.1.1 k.2
def q (k : u.Event) := u.R k.1.1 k.2
def toG (k : u.Event) : Fin a :=
  if u.tag k.1=2 then (if k.2.val<u.v k.1.1 then B k.1.1 else A k.1.1) else send k.1.1 (u.tag k.1)
def links : Shape u.Link u.blk next59 A B u.tag u.pt u.p u.q u.toG where
  plus k := ⟨k.1.1,k.2,false⟩
  minus k := ⟨k.1.1,k.2,true⟩
  slots _ := ⟨rfl,rfl,rfl,rfl⟩
  dest k e := by rw [toG,if_neg (show u.tag k.1≠2 from e)];rfl

theorem row (i : Fin a) : Fintype.card (u.Row i)=u.M i := by
  simp [Row,M,Nat.mul_comm]
def house (i : Fin a) : Fin (u.M i) ↪ u.Point :=
  ⟨fun j => ⟨i,(Fintype.equivFinOfCardEq (u.row i)).symm j⟩,by intro j k e; simpa using e⟩
include u in
theorem back (i : Fin a) : prev59 (next59 i)=i := (cycle59 (by have := u.lo;omega) i).1
theorem size : Fintype.card u.Point=∑ i, u.M i := by
  simp only [Point,Fintype.card_sigma,u.row]

include u in
theorem distinct (i : Fin a) :
    next59 i≠i ∧ A i≠i ∧ A i≠next59 i ∧ B i≠i ∧ B i≠next59 i ∧ B i≠A i ∧
    B (next59 i)≠i ∧ B (next59 i)≠next59 i ∧ B (next59 i)≠A i ∧ B (next59 i)≠B i := by
  obtain ⟨d,e,f,g,h,_,k,_,_,l,m,_⟩ := routes u.lo u.hi i
  exact ⟨(cycle59 (by have := u.lo;omega) i).2.2.2.1,d,e,f,g,h,k,
    (routes u.lo u.hi (next59 i)).2.2.1,l,m⟩
theorem adj (g:Fin a):Fintype.card {x:u.Point//u.blk x=g ∨ u.blk x=next59 g}=
    u.M g+u.M (next59 g):=by
  let f:u.Row g ⊕ u.Row (next59 g)→{x:u.Point//u.blk x=g ∨ u.blk x=next59 g}:=
    Sum.elim (fun j=>⟨⟨g,j⟩,.inl rfl⟩) (fun j=>⟨⟨next59 g,j⟩,.inr rfl⟩)
  have ne:next59 g≠g:=(cycle59 (by have:=u.lo;omega) g).2.2.2.1
  have inj:Function.Injective f:=by
    rintro (x|x) (y|y) h <;> have hh:=congrArg Subtype.val h <;> simp [f,ne,Ne.symm ne] at hh ⊢ <;> exact hh
  have sur:Function.Surjective f:=by
    rintro ⟨⟨i,j⟩,h⟩
    change i=g ∨ i=next59 g at h
    rcases h with h|h
    · subst i;exact ⟨.inl j,rfl⟩
    subst i;exact ⟨.inr j,rfl⟩
  rw [←Fintype.card_congr (Equiv.ofBijective f ⟨inj,sur⟩),Fintype.card_sum,u.row,u.row]

theorem dropped (g:Fin a):Nat.card (zset193 u.blk next59 g)=u.M g+u.M (prev59 g):=by
  have eq:zset193 u.blk next59 g={x|u.blk x=prev59 g ∨ u.blk x=next59 (prev59 g)}:=by
    ext x
    have f:next59 (u.blk x)=g ↔ u.blk x=prev59 g:=by
      constructor
      · intro h;rw [←h,u.back]
      intro h;rw [h,(cycle59 (by have:=u.lo;omega) g).2.1]
    change u.blk x=g ∨ next59 (u.blk x)=g ↔ _
    rw [f]
    simp only [Set.mem_ofPred_eq,(cycle59 (by have:=u.lo;omega) g).2.1,or_comm]
  rw [eq]
  change Nat.card {x:u.Point//u.blk x=prev59 g ∨ u.blk x=next59 (prev59 g)}=_
  rw [Nat.card_eq_fintype_card,u.adj,(cycle59 (by have:=u.lo;omega) g).2.1,Nat.add_comm]

end Plan
end
end RectangularH3.U2Jan.Relay
