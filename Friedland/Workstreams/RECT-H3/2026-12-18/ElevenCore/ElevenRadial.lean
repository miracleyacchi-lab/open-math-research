import ElevenEquations

namespace RectangularH3.ElevenCore

/-- Rows are actual radial products followed by the coordinate vectors
of one marked row. This matches the preliminary rank test in core8.py. -/
def augmentedRadial (n h seed : ℕ) (i : Fin 8) :
    Matrix (Fin (8*n-h) ⊕ Fin n) (Fin 8 × Fin n) F :=
  fun r p =>
    match r with
    | .inl j => first n seed j.val p.1.val * second n seed j.val p.2.val
    | .inr v => if p.1 = i ∧ p.2 = v then 1 else 0

def radial (n h seed : ℕ) :
    Matrix (Fin (8*n-h)) (Fin 8 × Fin n) F :=
  fun j p => first n seed j.val p.1.val * second n seed j.val p.2.val

/-- A trivial kernel for the transpose of the augmented matrix implies
independence of the radial products alone. -/
theorem radial_independent_of_augmented (n h seed : ℕ) (i : Fin 8)
    (ha : ∀ z : (Fin (8*n-h) ⊕ Fin n) → F,
      (augmentedRadial n h seed i).transpose.mulVec z = 0 → z = 0)
    (x : Fin (8*n-h) → F)
    (hx : (radial n h seed).transpose.mulVec x = 0) : x = 0 := by
  let z : (Fin (8*n-h) ⊕ Fin n) → F := Sum.elim x (fun _ => 0)
  have hz : (augmentedRadial n h seed i).transpose.mulVec z = 0 := by
    funext p
    have hp := congrFun hx p
    simpa [Matrix.mulVec, Matrix.dotProduct, Matrix.transpose, augmentedRadial,
      radial, z, Fintype.sum_sum_type] using hp
  have hzero := ha z hz
  funext j
  exact congrFun hzero (Sum.inl j)

/-- No nonzero marked-row vector can be a linear combination of radial
products if the augmented rows are independent. -/
theorem marked_row_disjoint (n h seed : ℕ) (i : Fin 8)
    (ha : ∀ z : (Fin (8*n-h) ⊕ Fin n) → F,
      (augmentedRadial n h seed i).transpose.mulVec z = 0 → z = 0)
    (x : Fin (8*n-h) → F) (y : Fin n → F)
    (he : (augmentedRadial n h seed i).transpose.mulVec (Sum.elim x y) = 0) :
    y = 0 := by
  have hz := ha (Sum.elim x y) he
  funext j
  exact congrFun hz (Sum.inr j)

#print axioms radial_independent_of_augmented
#print axioms marked_row_disjoint

end RectangularH3.ElevenCore
