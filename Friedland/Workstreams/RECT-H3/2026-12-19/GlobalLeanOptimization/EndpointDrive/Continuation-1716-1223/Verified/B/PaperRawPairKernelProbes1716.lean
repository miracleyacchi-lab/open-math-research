import PaperLiteralGammaRank1550
import PaperActualKernelRanks1550

namespace RectangularH3.PaperPencil
open Matrix MvPolynomial Module LinearMap RectangularH3.SharedSpine
noncomputable section

abbrev PaperRawPairVars1716 (a b r : ℕ) (O : Type) :=
  ((Fin r×Fin a)⊕(Fin r×Fin b))⊕(O×Fin r)

abbrev PaperRawFVars1716 (a b r : ℕ) := Fin r×(Fin a×Fin b)

def paperRawX1716 {K O : Type} {a b r : ℕ}
    (u : PaperRawPairVars1716 a b r O→K) (i : Fin r) (j : Fin a) : K :=
  u (.inl (.inl (i,j)))
def paperRawY1716 {K O : Type} {a b r : ℕ}
    (u : PaperRawPairVars1716 a b r O→K) (i : Fin r) (j : Fin b) : K :=
  u (.inl (.inr (i,j)))
def paperRawGamma1716 {K O : Type} {a b r : ℕ}
    (u : PaperRawPairVars1716 a b r O→K) : Matrix O (Fin r) K :=
  fun o i=>u (.inr (o,i))

/-- One polynomial matrix of all original pair and Gamma equations.
All rank probes below use exactly its raw variable space. -/
def paperRawKernelPoly1716 (a b r : ℕ) (O : Type) :=
  paperLiteralGamma1550
    (paperRawX1716 (a:=a) (b:=b) (r:=r) (O:=O) (X : _→MvPolynomial _ ℂ))
    (paperRawY1716 (a:=a) (b:=b) (r:=r) (O:=O) (X : _→MvPolynomial _ ℂ))
    (paperRawGamma1716 (a:=a) (b:=b) (r:=r) (O:=O) (X : _→MvPolynomial _ ℂ))

theorem paperRawKernelPoly_eval1716 {O : Type} {a b r : ℕ}
    (u : PaperRawPairVars1716 a b r O→ℂ) :
    (paperRawKernelPoly1716 a b r O).map (eval u)=
      paperLiteralGamma1550 (paperRawX1716 u) (paperRawY1716 u) (paperRawGamma1716 u) := by
  rw [paperRawKernelPoly1716,paperLiteralGamma_map1550]
  congr 1
  · funext i j
    simp [paperRawX1716]
  · funext i j
    simp [paperRawY1716]
  · ext o i
    simp [paperRawGamma1716]

def paperRawSupportProbe1716 (a b r : ℕ) (O : Type) :
    Matrix (Fin a×Fin b) (Fin r)
      (MvPolynomial (PaperRawPairVars1716 a b r O⊕PaperRawFVars1716 a b r) ℂ) :=
  paperLiteralSupport1550 (fun j=>X (.inr j))

def paperRawOwnerProbe1716 (a b r : ℕ) (O : Type) (i : Fin r) :
    Matrix (MarkPairArm a b r) (Fin r)
      (MvPolynomial (PaperRawPairVars1716 a b r O⊕PaperRawFVars1716 a b r) ℂ) :=
  rawPairNormalConstraint
    (paperRawX1716 (a:=a) (b:=b) (r:=r) (O:=O) (fun s=>X (.inl s)))
    (paperRawY1716 (a:=a) (b:=b) (r:=r) (O:=O) (fun s=>X (.inl s)))
    i * paperRawSupportProbe1716 a b r O

theorem paperRawSupportProbe_eval1716 {O : Type} {a b r : ℕ}
    (u : PaperRawPairVars1716 a b r O→ℂ) (F : PaperRawFVars1716 a b r→ℂ) :
    (paperRawSupportProbe1716 a b r O).map (eval (Sum.elim u F))=paperLiteralSupport1550 F := by
  ext t i
  simp [paperRawSupportProbe1716,paperLiteralSupport1550]

theorem paperRawOwnerProbe_eval1716 {O : Type} {a b r : ℕ}
    (u : PaperRawPairVars1716 a b r O→ℂ) (F : PaperRawFVars1716 a b r→ℂ) (i : Fin r) :
    (paperRawOwnerProbe1716 a b r O i).map (eval (Sum.elim u F))=
      rawPairNormalConstraint (paperRawX1716 u) (paperRawY1716 u) i *paperLiteralSupport1550 F := by
  rw [paperRawOwnerProbe1716,Matrix.map_mul,paperRawSupportProbe_eval1716,
    rawPairNormalConstraint_map]
  congr 2 <;> funext j t <;> simp [paperRawX1716,paperRawY1716]

#print axioms paperRawKernelPoly_eval1716
#print axioms paperRawSupportProbe_eval1716
#print axioms paperRawOwnerProbe_eval1716
end
end RectangularH3.PaperPencil
