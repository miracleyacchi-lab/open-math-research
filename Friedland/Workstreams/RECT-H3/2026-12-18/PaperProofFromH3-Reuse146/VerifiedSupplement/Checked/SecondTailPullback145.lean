import SecondTailFactorCore145

namespace RectangularH3.Second.TailFlat145
open Matrix
open scoped BigOperators

/-- The actual first factor is a sparse 22-term row dot product, not
a materialized 286-column dense row. -/
theorem tail_pullback_entry (W : FlatW) (i : Fin 11) (k : Fin 44) :
    (tailLeft * W.submatrix pairRow181.symm id) i k =
      ∑ j : Fin 22, y181 lastT j * W (pairRow181.symm (tailI i,j)) k := by
  simpa only [tailLeft, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    id_eq] using ownArm_left (x181 lastT) (y181 lastT)
      (fun q => W (pairRow181.symm q) k) (tailI i)

#print axioms tail_pullback_entry
end RectangularH3.Second.TailFlat145
