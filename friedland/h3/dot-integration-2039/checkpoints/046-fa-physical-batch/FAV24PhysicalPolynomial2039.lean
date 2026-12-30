import FAV24ActualCofactorGrid2039
import FAV24ReceiverBlocks2039
import FAV24CofactorMap2039

open RectangularH3 Matrix MvPolynomial
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section
variable {a b c r : ℕ} {Q P H : Type*} [Fintype Q] [Fintype P] [DecidableEq Q] [DecidableEq H]
variable {R : Type*} [CommRing R]

abbrev PhysicalColumns2039 a b c r Q P := (ArmIndex a b c r ⊕ Q) ⊕ P

def physicalBaseX2039 (owner : Fin r→Fin a) (t : Fin r) (i : Fin a) : R :=
  if i=owner t then 1 else 0

def physicalBaseD2039 (owner : Fin r→Fin a) (next : Fin a→Fin a)
    (l u : Q→Fin r) (Y : Fin r→Fin b→R) (Z : Fin r→Fin c→R) :
    Matrix (TensorIndex a b c) Q R := fun i q =>
      if i.1=next (owner (l q)) then Y (l q) i.2.1*Z (u q) i.2.2 else 0

/-- A single polynomial matrix: actual zero-chart tangent rows,
literal divided base columns, and the cofactor-weighted leading columns. -/
def physicalMatrix2039 (owner : Fin r→Fin a) (next : Fin a→Fin a)
    (l u : Q→Fin r) (Y : Fin r→Fin b→R) (Z : Fin r→Fin c→R)
    (L : Fin a→Q→P→R)
    (s : P→Fin r) (m : P→Fin b→Fin r) (src : P→Fin b→Bool)
    (q0 : P→Q) (qs : P→Fin b→Q) :
    Matrix (TensorIndex a b c) (PhysicalColumns2039 a b c r Q P) R :=
  ((tangentMatrix (physicalBaseX2039 owner) Y Z).fromCols
    (physicalBaseD2039 owner next l u Y Z)).fromCols
    (fun i p=>∑q,L i.1 q p*Y (l q) i.2.1*Z (u q) i.2.2*
      cofactorW2039 Y s m src q0 qs q p)

variable {S : Type*} [CommRing S]

omit [Fintype P] in
theorem physicalMatrix_map2039 (f : R→+* S)
    (owner : Fin r→Fin a) (next : Fin a→Fin a) (l u : Q→Fin r)
    (Y : Fin r→Fin b→R) (Z : Fin r→Fin c→R) (L : Fin a→Q→P→R)
    (s : P→Fin r) (m : P→Fin b→Fin r) (src : P→Fin b→Bool)
    (q0 : P→Q) (qs : P→Fin b→Q) :
    (physicalMatrix2039 owner next l u Y Z L s m src q0 qs).map f =
      physicalMatrix2039 owner next l u (fun i j=>f (Y i j))
        (fun i j=>f (Z i j)) (fun i q p=>f (L i q p)) s m src q0 qs := by
  classical
  have hX : (fun i j=>f (physicalBaseX2039 owner i j : R)) =
      (physicalBaseX2039 owner : Fin r→Fin a→S) := by
    funext i j
    by_cases h : j=owner i <;> simp [physicalBaseX2039,h]
  have hT := tangentMatrix_map f (physicalBaseX2039 owner : Fin r→Fin a→R) Y Z
  rw [hX] at hT
  ext i (j|p)
  · rcases j with j|q
    · exact congrFun (congrFun hT i) j
    · change f (physicalBaseD2039 owner next l u Y Z i q)=
        physicalBaseD2039 owner next l u (fun i j=>f (Y i j)) (fun i j=>f (Z i j)) i q
      by_cases h : i.1=next (owner (l q)) <;> simp [physicalBaseD2039,h]
  · have hW := cofactorW_map2039 f Y s m src q0 qs
    change f (∑q,L i.1 q p*Y (l q) i.2.1*Z (u q) i.2.2*
      cofactorW2039 Y s m src q0 qs q p)=_
    simp only [map_sum,map_mul]
    apply Finset.sum_congr rfl
    intro q _
    rw [show f (cofactorW2039 Y s m src q0 qs q p)=_ from
      congrFun (congrFun hW q) p]

/-- Exact physical owner tag, including first-axis ordinary arms and
next-owner divided base columns. -/
def physicalColumnOwner2039 (owner : Fin r→Fin a) (next : Fin a→Fin a)
    (l : Q→Fin r) (dest : P→Fin a) : PhysicalColumns2039 a b c r Q P→Fin a
| .inl (.inl (_j,.inl i)) => i
| .inl (.inl (j,.inr _)) => owner j
| .inl (.inr q) => next (owner (l q))
| .inr p => dest p

omit [Fintype P] in
theorem physicalMatrix_support2039
    (owner : Fin r→Fin a) (next : Fin a→Fin a) (l u : Q→Fin r)
    (Y : Fin r→Fin b→R) (Z : Fin r→Fin c→R) (L : Fin a→Q→P→R)
    (s : P→Fin r) (m : P→Fin b→Fin r) (src : P→Fin b→Bool)
    (q0 : P→Q) (qs : P→Fin b→Q) (dest : P→Fin a)
    (one : ∀i q p,i≠dest p→
      (q=q0 p ∨ ∃j,src p j=true∧q=qs p j)→L i q p=0) :
    ∀i j col,physicalColumnOwner2039 owner next l dest col≠i →
        physicalMatrix2039 owner next l u Y Z L s m src q0 qs (i,j) col=0 := by
  classical
  intro i j col h
  rcases j with ⟨j,k⟩
  rcases col with (col|p)
  · rcases col with (col|q)
    · rcases col with ⟨t,arm⟩
      rcases arm with (arm|arm)
      · have hn : arm≠i := h
        change tangentMatrix (physicalBaseX2039 owner) Y Z (i,j,k) (t,.inl arm)=0
        simp [tangentMatrix,hn]
      · have hn : i≠owner t := Ne.symm h
        rcases arm with (x|x)
        · change tangentMatrix (physicalBaseX2039 owner) Y Z (i,j,k) (t,.inr (.inl x))=0
          simp [tangentMatrix,physicalBaseX2039,hn]
        · change tangentMatrix (physicalBaseX2039 owner) Y Z (i,j,k) (t,.inr (.inr x))=0
          simp [tangentMatrix,physicalBaseX2039,hn]
    · have hn : i≠next (owner (l q)) := Ne.symm h
      change physicalBaseD2039 owner next l u Y Z (i,j,k) q=0
      simp [physicalBaseD2039,hn]
  · change ∑q,L i q p*Y (l q) j*Z (u q) k*
      cofactorW2039 Y s m src q0 qs q p=0
    apply Finset.sum_eq_zero
    intro q _
    by_cases hs : q=q0 p ∨ ∃j,src p j=true∧q=qs p j
    · simp [one i q p (Ne.symm h) hs]
    · have h0 : q≠q0 p := fun h=>hs (.inl h)
      have hq (j : Fin b) (h : src p j=true) : q≠qs p j :=
        fun h' =>hs (.inr ⟨j,h,h'⟩)
      simp [cofactorW2039_zero Y s m src q0 qs q p h0 hq]

#print axioms physicalMatrix_map2039
#print axioms physicalMatrix_support2039
end
end RectangularH3.FA2039S
