module
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

public theorem logicalLeaf1312 : True :=
  (fun (_ : (1 : Matrix (Fin 1) (Fin 1) ℤ).det = 1) => True.intro) Matrix.det_one
