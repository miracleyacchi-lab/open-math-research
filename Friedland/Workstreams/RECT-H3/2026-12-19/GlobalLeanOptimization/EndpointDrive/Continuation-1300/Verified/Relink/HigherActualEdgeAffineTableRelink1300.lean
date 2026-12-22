import HigherActualEdgeCommonOpenRelink1300
import Mathlib.Tactic.Abel

namespace RectangularH3.LowDeficit
open MvPolynomial RectangularH3.Contact

variable {G V I : Type*} [Fintype G] [Fintype I] [DecidableEq I]

/-- The same table of freely varied endpoint blocks at all edges.
Offsets are fixed from the initial actual chart (including fixed H). -/
noncomputable def higherEdgeAffineTable (src dst : G → V) (offset : V → Matrix I I ℂ)
    (g : G) : Matrix I I (MvPolynomial (V × I × I) ℂ) :=
  fun i j => (X (dst g,i,j) + C (offset (dst g) i j)) -
    (X (src g,i,j) + C (offset (src g) i j))

/-- Every actual one-block change with different endpoints admits its
single edge specialization while sharing the complete physical table.
The outcome leaves the entire table generic, i.e. not diagonal. -/
theorem higher_actual_affine_edge_open (src dst : G → V)
    (diff : ∀ g, dst g ≠ src g) (offset : V → Matrix I I ℂ) :
    Generic (fun z : V × I × I → ℂ => ∀ g,
      (((higherEdgeAffineTable src dst offset g).map (eval z)).charpoly).Separable) := by
  classical
  apply higher_actual_edge_common_open
  intro g
  let f (i : I) : ℂ := ((Fintype.equivFin I i).val : ℂ)
  have hf : Function.Injective f :=
    (Nat.cast_injective.comp (Fin.val_injective.comp (Fintype.equivFin I).injective))
  let E := Matrix.diagonal f
  let z : V × I × I → ℂ := fun (v,i,j) => if v = dst g then
    E i j - offset (dst g) i j + offset (src g) i j else 0
  refine ⟨z,?_⟩
  have he : (higherEdgeAffineTable src dst offset g).map (eval z) = E := by
    ext i j
    have h : src g ≠ dst g := Ne.symm (diff g)
    simp [higherEdgeAffineTable,z,h]
    abel
  rw [he,Matrix.charpoly_diagonal,Polynomial.separable_prod_X_sub_C_iff]
  exact hf

#print axioms higher_actual_affine_edge_open
end RectangularH3.LowDeficit
