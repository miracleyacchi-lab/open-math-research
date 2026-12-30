import FAR5PivotKernelFromInverseV22039
import FAR5ReducedCouplingV32039

open Matrix
open scoped BigOperators
namespace FACombo.R5
noncomputable section
variable {K : Type*} [Field K]
variable {a b r : ℕ}

abbrev Cell (a b:ℕ) := Fin b×Fin a
abbrev Arm (a b:ℕ) := Fin a⊕Fin b

/-- Actual radial coefficient matrix in the original pair labels. -/
def radialRows (X:Fin r→Fin a→K) (Y:Fin r→Fin b→K) : Matrix (Fin r) (Cell a b) K :=
  fun t ij=>X t ij.2*Y t ij.1

/-- The two true owner-arm equations, before any choice of independent
rows. In particular the row coefficient is a real original x/y mark. -/
def armRows (X:Fin r→Fin a→K) (Y:Fin r→Fin b→K) (t:Fin r) : Matrix (Arm a b) (Cell a b) K :=
  fun i uv=>Sum.elim (fun j=>if uv.2=j then Y t uv.1 else 0)
    (fun j=>if uv.1=j then X t uv.2 else 0) i


#print axioms Cell
#print axioms Arm
#print axioms radialRows
#print axioms armRows
end
end FACombo.R5
