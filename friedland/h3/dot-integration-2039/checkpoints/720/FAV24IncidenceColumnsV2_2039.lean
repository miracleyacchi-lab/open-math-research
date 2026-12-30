import FAV24IncidencePlanV2_2039
import FAV24IncidenceAdjugate2039
open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section
variable {a b c r : Nat} (P : IncPlan a b r)
abbrev IncQ := Σ i : Fin a, Σ j : Fin (P.M i), {h : Fin (P.M i) // h≠j}
abbrev IncJ := ArmIndex a b c r ⊕ IncQ P
abbrev IncRows (i : Fin a) := Σ _g : {g : Fin a // g∈P.full i}, Fin b
def incPoint (i : Fin a) (h : Fin (P.M i)) : Fin r := P.labels ⟨i,h⟩
def incOwner (t : Fin r) : Fin a := (P.labels.symm t).1
def incL (q : IncQ P) : Fin r := incPoint P q.1 q.2.2.val
def incU (q : IncQ P) : Fin r := incPoint P q.1 q.2.1
def incS (t : Fin r) : ℂ := ((P.labels.symm t).2.val+1 : Nat)
def incV (θ : ℂ) (t : Fin r) (g : Fin a) : ℂ :=
  incS P t * ((if g∈P.full (incOwner P t) then 1 else 0) +
    (if 0<P.d (incOwner P t) ∧ g=P.special (incOwner P t) then θ else 0))
def incFullPairs (Y : Fin r → Fin b → ℂ) (Z : Fin r → Fin c → ℂ) :
    Matrix (TensorIndex a b c) (IncQ P) ℂ := fun t q =>
  if t.1∈P.full q.1 then Y (incL P q) t.2.1 * Z (incU P q) t.2.2 else 0
def incSpecialPairs (Y : Fin r → Fin b → ℂ) (Z : Fin r → Fin c → ℂ) :
    Matrix (TensorIndex a b c) (IncQ P) ℂ := fun t q =>
  if 0<P.d q.1 ∧ t.1=P.special q.1 then Y (incL P q) t.2.1 * Z (incU P q) t.2.2 else 0
def incBaseX (t : Fin r) (i : Fin a) : ℂ := if i=incOwner P t then 1 else 0
def incBase (Y : Fin r → Fin b → ℂ) (Z : Fin r → Fin c → ℂ) :
    Matrix (TensorIndex a b c) (ArmIndex a b c r ⊕ IncQ P) ℂ :=
  (tangentMatrix (incBaseX P) Y Z).fromCols (incFullPairs P Y Z)
def incPerturb (Y : Fin r → Fin b → ℂ) (Z : Fin r → Fin c → ℂ) :
    Matrix (TensorIndex a b c) (ArmIndex a b c r ⊕ IncQ P) ℂ :=
  (0 : Matrix (TensorIndex a b c) (ArmIndex a b c r) ℂ).fromCols (incSpecialPairs P Y Z)
def incLocalA (Y : Fin r → Fin b → ℂ) (i : Fin a) (j : Fin (P.M i)) :
    Matrix (IncRows P i) (IncRows P i) ℂ := fun row k =>
  match (P.piv i).symm k with
  | .inl h => Y (incPoint P i ((P.split i j) (.inl h)).val) row.2
  | .inr ⟨g,.inl _⟩ => if row.1=g then Y (incPoint P i j) row.2 else 0
  | .inr ⟨g,.inr h⟩ => if row.1=g then Y (incPoint P g.val h) row.2 else 0
def incLocalF (Z : Fin r → Fin c → ℂ) (i : Fin a) (j : Fin (P.M i)) :
    Matrix (TensorIndex a b c) (IncRows P i) ℂ := fun t row =>
  if t.1=row.1.val ∧ t.2.1=row.2 then Z (incPoint P i j) t.2.2 else 0
def incLocalC (Z : Fin r → Fin c → ℂ) (i : Fin a) (j : Fin (P.M i)) :
    Matrix (ArmIndex a b c r ⊕ IncQ P) (IncRows P i) ℂ := fun col k =>
  match (P.piv i).symm k with
  | .inl h => if col=Sum.inr ⟨i,j,(P.split i j) (.inl h)⟩ then 1 else 0
  | .inr ⟨g,.inl _⟩ => if col=Sum.inl (incPoint P i j,Sum.inl g.val) then 1 else 0
  | .inr ⟨g,.inr h⟩ =>
      match col with
      | .inl (t,.inr (.inr w)) => if t=incPoint P g.val h then Z (incPoint P i j) w else 0
      | _ => 0
def incTailVector (i : Fin a) (j : Fin (P.M i)) (h : Fin (P.d i)) :
    (ArmIndex a b c r ⊕ IncQ P)→ℂ :=
  fun col=>if col=Sum.inr ⟨i,j,(P.split i j) (.inr h)⟩ then 1 else 0
def incTailLocal (Y : Fin r → Fin b → ℂ) (i : Fin a) (j : Fin (P.M i)) (h : Fin (P.d i)) :
    IncRows P i→ℂ := fun row=>Y (incPoint P i ((P.split i j) (.inr h)).val) row.2
def incTailK (Y : Fin r → Fin b → ℂ) (Z : Fin r → Fin c → ℂ) (i : Fin a) (j : Fin (P.M i)) (h : Fin (P.d i)) :
    (ArmIndex a b c r ⊕ IncQ P)→ℂ :=
  incKernel (incLocalA P Y i j) (incLocalC P Z i j) (incTailVector P (c:=c) i j h) (incTailLocal P Y i j h)
#print axioms incLocalA
#print axioms incLocalC
#print axioms incTailK
end
end RectangularH3.FA2039S
