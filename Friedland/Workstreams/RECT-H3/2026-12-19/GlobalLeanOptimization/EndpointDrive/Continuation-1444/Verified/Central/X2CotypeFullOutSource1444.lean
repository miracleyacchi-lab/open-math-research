import X2CotypePhysicalSourceAction1419

namespace RectangularH3.X2
open Matrix

variable {K F A D U E : Type*} [CommRing K]
  [Fintype F] [DecidableEq F] [Fintype A]

/-- Adapted source with literal W, literal scaled W′, completion *inside
the same Out preimage*, then the ambient complement. Thus the whole Out
preimage, not just the marked part, has constrained target coordinates. -/
def cotypeFullOutSource1444 (W : Matrix F A K) (WP : Matrix A D K)
    (d : F → K) (ROut : Matrix F U K) (RRest : Matrix F E K) :
    Matrix F (A ⊕ (D ⊕ U) ⊕ E) K :=
  fromCols W (fromCols (fromCols (diagonal d * (W*WP)) ROut) RRest)

theorem x2_full_out_source_action1444
    (W : Matrix F A K) (WP : Matrix A D K) (d : F → K)
    (ROut : Matrix F U K) (RRest : Matrix F E K) (π : Equiv.Perm F) :
    cotypeFullOutSource1444 (W.submatrix π.symm id) WP (d ∘ π.symm)
      (ROut.submatrix π.symm id) (RRest.submatrix π.symm id) =
      (cotypeFullOutSource1444 W WP d ROut RRest).submatrix π.symm id := by
  ext i j
  rcases j with (j|((j|j)|j))
  · rfl
  · change (diagonal (d ∘ π.symm) * (W.submatrix π.symm id * WP)) i j =
      (diagonal d * (W*WP)) (π.symm i) j
    rw [Matrix.diagonal_mul,Matrix.diagonal_mul]
    rfl
  · rfl
  · rfl

#print axioms x2_full_out_source_action1444
end RectangularH3.X2
