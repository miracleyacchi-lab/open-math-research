import FAV24PhysicalRecipe2039
import FAV24CommonGrid2039

namespace RectangularH3.FA2039S
open RectangularH3 Matrix

/-- A common literal V24 physical chart. All fields are finite label
maps or the actual scalar rate/order/isolation equations. In particular
there is no supplied rank, no independent cofactor matrix, and no
geometric witness, either per receiver or for the final tensor. -/
structure PhysicalChart2039 (a b c r : ℕ) (Q P H : Type*)
    [Fintype Q] [Fintype P] [DecidableEq Q] [DecidableEq H] where
  owner : Fin r → Fin a
  next : Fin a → Fin a
  noFix : ∀i,next i≠i
  l : Q → Fin r
  u : Q → Fin r
  same : ∀q,owner (l q)=owner (u q)
  source : P → Fin r
  evalMark : P → Fin r
  basis : P → Fin b → Fin r
  src : P → Fin b → Bool
  q0 : P → Q
  qs : P → Fin b → Q
  dest : P → Fin a
  hl0 : ∀p,l (q0 p)=source p
  hls : ∀p i,src p i=true → l (qs p i)=basis p i
  hu0 : ∀p,u (q0 p)=evalMark p
  hus : ∀p i,src p i=true → u (qs p i)=evalMark p
  nextOwner : ∀p i,src p i=false → owner (basis p i)=next (owner (evalMark p))
  G : ℕ
  hG : 0<G
  group : Fin r → H
  center : H → ℂ
  centerInj : Function.Injective center
  α : Fin r→ℕ
  β : Fin r→ℕ
  A : P→ℕ
  B : P→ℕ
  v : Fin r → Fin a → ℂ
  slopeDistinct : ∀q,l q≠u q → group (l q)=group (u q)→β (l q)≠β (u q)
  sameOrder : ∀q p,cofactorIndexSupport2039 src q0 qs q p → l q≠u q→
    group (l q)=group (u q) → A p+min (β (l q)) (β (u q))≤B p+min (α (l q)) (α (u q))
  crossOrder : ∀q p,cofactorIndexSupport2039 src q0 qs q p → group (l q)≠group (u q)→
    A p<B p+G+min (α (l q)) (α (u q))
  isolation : ∀i q p,i≠dest p → cofactorIndexSupport2039 src q0 qs q p→
    packetLeadRow2039 owner next l u group α β A B v i q p=0

namespace PhysicalChart2039
noncomputable section
variable {a b c r : ℕ} {Q P H : Type*} [Fintype Q] [Fintype P]
  [DecidableEq Q] [DecidableEq H]
variable (C : PhysicalChart2039 a b c r Q P H)
def lead := packetLeadRow2039 C.owner C.next C.l C.u C.group C.α C.β C.A C.B C.v
def mat (Y : Fin r → Fin b → ℂ) (Z : Fin r → Fin c → ℂ) :
    Matrix (TensorIndex a b c) (PhysicalColumns2039 a b c r Q P) ℂ :=
  physicalMatrix2039 C.owner C.next C.l C.u Y Z C.lead C.source C.basis C.src C.q0 C.qs
def tags := physicalColumnOwner2039 (b:=b) (c:=c) C.owner C.next C.l C.dest

theorem support (Y : Fin r → Fin b → ℂ) (Z : Fin r → Fin c → ℂ) :
    ∀i j col,C.tags col≠i → C.mat Y Z (i,j) col=0 := by
  apply physicalMatrix_support2039
  intro i q p hi h
  exact C.isolation i q p hi h

/-- Common-open result on the one chart, using each genuine actual
receiver specialization. -/
theorem grid_of_receiver_fills
    (h : ∀g,∃Y : Fin r → Fin b → ℂ,∃Z : Fin r → Fin c → ℂ,
      Function.Surjective (receiverBlock2039 (C.mat Y Z) C.tags g).mulVec) :
    GridSpan a b c r :=
  grid_of_actual_receiver_witnesses2039 C.owner C.next C.noFix C.l C.u C.same
    C.source C.evalMark C.basis C.src C.q0 C.qs C.dest C.hl0 C.hls C.hu0 C.hus C.nextOwner
    C.G C.hG C.group C.center C.centerInj C.α C.β C.A C.B C.v C.slopeDistinct
    C.sameOrder C.crossOrder C.isolation h

end
end PhysicalChart2039
#print axioms PhysicalChart2039.support
#print axioms PhysicalChart2039.grid_of_receiver_fills
end RectangularH3.FA2039S
