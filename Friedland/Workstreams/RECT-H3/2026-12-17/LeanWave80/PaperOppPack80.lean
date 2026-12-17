import PaperOppositeRectangle79
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace RectangularH3.Paper
variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

abbrev OppLabel80 (i : I) (j : J) :=
  Option {p : I × J // p.1 ≠ i ∧ p.2 ≠ j}

def oppX80 (i : I) (j : J) (r : OppLabel80 i j) : I → K :=
  Pi.single (oppCells79 i j r).1 1

def oppY80 (i : I) (j : J) (r : OppLabel80 i j) : J → K :=
  Pi.single (oppCells79 i j r).2 1

def oppPack80 (i : I) (j : J) : Matrix (I × J) (OppLabel80 i j) K :=
  fun p r => oppX80 i j r p.1 * oppY80 i j r p.2

omit [Fintype I] [Fintype J] in
theorem oppPack_entry80 (i : I) (j : J) (p : I × J) (r : OppLabel80 i j) :
    oppPack80 (K := K) i j p r = basisCell79 (oppCells79 i j r) p :=
  (basisCell_product79 (oppCells79 i j r) p).symm

omit [Fintype I] [Fintype J] in
theorem oppPack_pivot80 (i : I) (j : J) :
    oppX80 (K := K) i j none = Pi.single i 1 ∧
    oppY80 (K := K) i j none = Pi.single j 1 := ⟨rfl, rfl⟩

omit [Fintype I] [Fintype J] in
theorem oppPack_minor80 (i : I) (j : J) :
    (oppPack80 (K := K) i j).submatrix (oppCells79 i j) id = 1 := by
  ext u v
  change oppPack80 i j (oppCells79 i j u) v = _
  rw [oppPack_entry80]
  by_cases h : u = v
  · subst v
    simp [basisCell79]
  · have he : oppCells79 i j v ≠ oppCells79 i j u :=
      fun hv => h ((oppCells79 i j).injective hv).symm
    simp [basisCell79, h, he.symm]

theorem oppPack_det80 (i : I) (j : J) :
    ((oppPack80 (K := K) i j).submatrix (oppCells79 i j) id).det = 1 := by
  rw [oppPack_minor80, Matrix.det_one]

theorem oppPack_injective80 (i : I) (j : J) :
    Function.Injective (oppPack80 (K := K) i j).mulVec := by
  rw [Matrix.mulVec_injective_iff]
  have he : (oppPack80 (K := K) i j).col = basisCell79 ∘ oppCells79 i j := by
    funext r p
    exact oppPack_entry80 i j p r
  rw [he]
  exact opposite_independent79 i j

#print axioms oppPack_minor80
#print axioms oppPack_det80
#print axioms oppPack_injective80
end RectangularH3.Paper
