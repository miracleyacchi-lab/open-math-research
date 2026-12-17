import CenteredProjection70
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Pi

/-! Matrix convention bridge. The actual physical rank-one tensor
Packet.box has exactly the function argument used in proj_box. -/
namespace RectangularH3.Centered.AmbientCharge
open Matrix

variable {S : Type*} [CommSemiring S]
variable {a b c r : ℕ}

def labelRows {m : ℕ} (y : Fin r → Fin b → S) (labels : Fin m → Fin r) :
    Matrix (Fin m) (Fin b) S := Matrix.of fun i j => y (labels i) j

theorem vecMul_labelRows {m : ℕ} (y : Fin r → Fin b → S)
    (labels : Fin m → Fin r) (u : Fin m → S) :
    vecMul u (labelRows y labels) = ∑ i, u i • y (labels i) := by
  funext j
  simp only [Matrix.vecMul_apply_eq_sum,labelRows,Matrix.of_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem proj_box {K E : Fin a → ℕ}
    (P : ∀ g, Matrix (Fin (K g)) (Fin b) S)
    (Q : ∀ g, Matrix (Fin (E g)) (Fin c) S)
    (x : Fin a → S) (y : Fin b → S) (z : Fin c → S) (i : Slots K E) :
    jointProj P Q (fun p => x p.1*(y p.2.1*z p.2.2)) i =
      x i.1*((P i.1).mulVec y i.2.1*(Q i.1).mulVec z i.2.2) := by
  simpa only [Matrix.mulVec_apply_eq_sum] using proj_product P Q x y z i

#print axioms vecMul_labelRows
#print axioms proj_box
end RectangularH3.Centered.AmbientCharge
