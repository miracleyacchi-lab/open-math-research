import ThirdG9WeightedStar2342

namespace RectangularH3.ThirdG9
noncomputable section
open Matrix MvPolynomial
open scoped BigOperators

def g9WeightedLiteralMatrix2342 {a b c r : ℕ} {S : Type*}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (base extra : Fin r → Fin c → ℂ) (order : Fin r → ℕ)
    (picks : S → G9WeightedPick2342 base order) :
    Matrix (TensorIndex a b c) (ArmIndex a b c r ⊕ S) (MvPolynomial Unit ℂ) :=
  fun u q => q.elim
    (fun q => tangentMatrix (fun t i => C (x t i)) (fun t j => C (y t j))
      (g9ThirdPathPoly base extra order) u q)
    (fun q => g9WeightedEntry2342 x y extra (picks q) u)

def g9PhysicalZeroMatrix2342 {a b c r : ℕ} {S : Type*}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (base extra : Fin r → Fin c → ℂ) (order : Fin r → ℕ)
    (picks : S → G9WeightedPick2342 base order) :
    Matrix (TensorIndex a b c) (ArmIndex a b c r ⊕ S) ℂ :=
  fun u q => q.elim (tangentMatrix x y base u)
    (fun k => g9WeightedFactor2342 x y (picks k) u.1 u.2.1 * extra (picks k).earlier u.2.2)

/-- At zero the required rows are the genuine G9 radial/cross forms, on
exactly the owners x/y and the routed target axis chosen for each pick. -/
theorem g9_weighted_literal_at_zero2342 {a b c r : ℕ} {S : Type*}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (base extra : Fin r → Fin c → ℂ) (order : Fin r → ℕ)
    (picks : S → G9WeightedPick2342 base order) :
    (g9WeightedLiteralMatrix2342 x y base extra order picks).map (eval fun _ => 0) =
      g9PhysicalZeroMatrix2342 x y base extra order picks := by
  ext u q
  cases q with
  | inl q =>
    change ((tangentMatrix (fun t i => C (x t i)) (fun t j => C (y t j))
      (g9ThirdPathPoly base extra order)).map (eval (fun _ => 0))) u q = tangentMatrix x y base u q
    rw [tangentMatrix_map]
    simp [g9ThirdPathPoly]
  | inr q => exact g9_weighted_entry_zero2342 x y extra (picks q) u

/-- Special-fibre surjectivity implies GridSpan for the exact tensor, with
no need for the two raw donor factors to coincide in either axis. -/
theorem grid_of_g9_weighted_literal2342 {a b c r : ℕ} {S : Type*} [Fintype S]
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (base extra : Fin r → Fin c → ℂ) (order : Fin r → ℕ)
    (picks : S → G9WeightedPick2342 base order)
    (hzero : Function.Surjective (g9PhysicalZeroMatrix2342 x y base extra order picks).mulVec) :
    GridSpan a b c r := by
  classical
  have h0 : Function.Surjective ((g9WeightedLiteralMatrix2342 x y base extra order picks).map
    (eval fun _ => 0)).mulVec := by rw [g9_weighted_literal_at_zero2342]; exact hzero
  apply grid_of_literal_star_specialization_next x y (g9ThirdPath base extra order)
    (g9WeightedLiteralMatrix2342 x y base extra order picks) h0
  intro e he
  let U := tangentMatrix x y (g9ThirdPath base extra order e)
  let sing (q : ArmIndex a b c r) (z : ℂ) : ArmIndex a b c r → ℂ := Pi.single q z
  let D : Matrix (ArmIndex a b c r) (ArmIndex a b c r ⊕ S) ℂ := fun p q =>
    q.elim (fun q => sing q 1 p) (fun k =>
      (e^(order (picks k).earlier+1))⁻¹ * g9WeightedCoeff2342 x y (picks k) p)
  refine ⟨D,?_⟩
  ext u q
  cases q with
  | inl q =>
    change ((tangentMatrix (fun t i => C (x t i)) (fun t j => C (y t j))
      (g9ThirdPathPoly base extra order)).map (eval (fun _ => e))) u q =
      U.mulVec (Pi.single q 1) u
    rw [tangentMatrix_map,Matrix.mulVec_single_one]
    simp [U,g9ThirdPathPoly,Matrix.col_apply]; rfl
  | inr q =>
    let k := picks q
    let e0 := e^(order k.earlier+1)
    change eval (fun _ => e) (g9WeightedEntry2342 x y extra k u) =
      U.mulVec (e0⁻¹ • g9WeightedCoeff2342 x y k) u
    have hmul := g9_weighted_entry_mul_power2342 x y extra k e u
    change eval (fun _ => e) (g9WeightedEntry2342 x y extra k u) * e0 =
      U.mulVec (g9WeightedCoeff2342 x y k) u at hmul
    rw [Matrix.mulVec_smul,Pi.smul_apply,← hmul,smul_eq_mul]
    symm
    calc
      _ = eval (fun _ => e) (g9WeightedEntry2342 x y extra k u) * (e0⁻¹ * e0) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (pow_ne_zero _ he),mul_one]

#print axioms g9_weighted_literal_at_zero2342
#print axioms grid_of_g9_weighted_literal2342
end
end RectangularH3.ThirdG9
