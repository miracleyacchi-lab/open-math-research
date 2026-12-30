import FAV24IncidencePolyTransport2039
open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section
variable {a b c r : Nat} (P:IncPlan a b r)
variable {R : Type*} [CommRing R]

def incLocalAR (Y:Fin r→Fin b→R) (i:Fin a) (j:Fin (P.M i)) :
    Matrix (IncRows P i) (IncRows P i) R := fun row k =>
  match (P.piv i).symm k with
  | .inl h => Y (incPoint P i ((P.split i j) (.inl h)).val) row.2
  | .inr ⟨g,.inl _⟩ => if row.1=g then Y (incPoint P i j) row.2 else 0
  | .inr ⟨g,.inr h⟩ => if row.1=g then Y (incPoint P g.val h) row.2 else 0

def incLocalFR (Z:Fin r→Fin c→R) (i:Fin a) (j:Fin (P.M i)) :
    Matrix (TensorIndex a b c) (IncRows P i) R := fun t row =>
  if t.1=row.1.val ∧ t.2.1=row.2 then Z (incPoint P i j) t.2.2 else 0

def incLocalCR (Z:Fin r→Fin c→R) (i:Fin a) (j:Fin (P.M i)) :
    Matrix (ArmIndex a b c r⊕IncQ P) (IncRows P i) R := fun col k =>
  match (P.piv i).symm k with
  | .inl h => if col=Sum.inr ⟨i,j,(P.split i j) (.inl h)⟩ then 1 else 0
  | .inr ⟨g,.inl _⟩ => if col=Sum.inl (incPoint P i j,Sum.inl g.val) then 1 else 0
  | .inr ⟨g,.inr h⟩ =>
      match col with
      | .inl (t,.inr (.inr w)) => if t=incPoint P g.val h then Z (incPoint P i j) w else 0
      | _ => 0

def incTailVectorR (i:Fin a) (j:Fin (P.M i)) (h:Fin (P.d i)) :
    (ArmIndex a b c r⊕IncQ P)→R :=
  fun col=>if col=Sum.inr ⟨i,j,(P.split i j) (.inr h)⟩ then 1 else 0

def incTailLocalR (Y:Fin r→Fin b→R) (i:Fin a) (j:Fin (P.M i)) (h:Fin (P.d i)) :
    IncRows P i→R := fun row=>Y (incPoint P i ((P.split i j) (.inr h)).val) row.2

def incTailKR (Y:Fin r→Fin b→R) (Z:Fin r→Fin c→R)
 (i:Fin a) (j:Fin (P.M i)) (h:Fin (P.d i)) : (ArmIndex a b c r⊕IncQ P)→R :=
  incKernel (incLocalAR P Y i j) (incLocalCR P Z i j)
    (incTailVectorR P (c:=c) (R:=R) i j h) (incTailLocalR P Y i j h)

def incKernelMatrixR (Y:Fin r→Fin b→R) (Z:Fin r→Fin c→R) :
    Matrix (ArmIndex a b c r⊕IncQ P) (IncK P) R :=
  fun col p=>incTailKR P Y Z p.1 p.2.1 p.2.2 col

def incSpecialPairsR (Y:Fin r→Fin b→R) (Z:Fin r→Fin c→R) :
    Matrix (TensorIndex a b c) (IncQ P) R := fun t q =>
  if 0<P.d q.1 ∧ t.1=P.special q.1 then
    Y (incL P q) t.2.1 * Z (incU P q) t.2.2 else 0

def incPerturbR (Y:Fin r→Fin b→R) (Z:Fin r→Fin c→R) :
    Matrix (TensorIndex a b c) (ArmIndex a b c r⊕IncQ P) R :=
  (0 : Matrix (TensorIndex a b c) (ArmIndex a b c r) R).fromCols (incSpecialPairsR P Y Z)

def incFullColsR (Z:Fin r→Fin c→R) : Matrix (TensorIndex a b c) (IncF P) R :=
  fun t p=>incLocalFR P Z p.1 p.2.1 t p.2.2

def incSpecialColsR (Y:Fin r→Fin b→R) (Z:Fin r→Fin c→R) :=
  incPerturbR P Y Z*incKernelMatrixR P Y Z

def incBaseXR (t:Fin r) (i:Fin a) : R := if i=incOwner P t then 1 else 0

def incIdealR (Y:Fin r→Fin b→R) (Z:Fin r→Fin c→R) :=
  ((tangentMatrix (incBaseXR (R:=R) P) Y Z).fromCols (incFullColsR P Z)).fromCols
    (incSpecialColsR P Y Z)

theorem incLocalAR_complex (Y:Fin r→Fin b→ℂ) (i:Fin a) (j:Fin (P.M i)) :
 incLocalAR P Y i j=incLocalA P Y i j := rfl

theorem incIdealR_complex (Y:Fin r→Fin b→ℂ) (Z:Fin r→Fin c→ℂ) :
 incIdealR P Y Z=incIdeal P Y Z := rfl

#print axioms incLocalAR_complex
#print axioms incIdealR_complex
end
end RectangularH3.FA2039S
