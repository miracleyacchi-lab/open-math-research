import ElevenParametricRows
import ElevenComplexRadial

namespace RectangularH3.ElevenCore

noncomputable def parametricRadial {I : Type*} (s : I)
    (n h : ℕ) (i : Fin 8) :
    Matrix (Fin (8*n-h) ⊕ Fin n) (Fin 8 × Fin n)
      (MvPolynomial (ProductVariable I) ℂ) :=
  fun r p =>
    match r with
    | .inl j =>
      MvPolynomial.X (s,j.val,false,p.1.val) *
      MvPolynomial.X (s,j.val,true,p.2.val)
    | .inr v => if p.1 = i ∧ p.2 = v then 1 else 0

def radialAssignment {I : Type*} (n seed : ℕ)
    (p : ProductVariable I) : ℂ :=
  if p.2.2.1 then secondInt n seed p.2.1 p.2.2.2
  else firstInt n seed p.2.1 p.2.2.2

theorem parametricRadial_replay {I : Type*} (s : I)
    (n h seed : ℕ) (i : Fin 8) :
    (parametricRadial s n h i).map (MvPolynomial.eval (radialAssignment n seed)) =
      augmentedRadialComplex n h seed i := by
  ext r p
  rcases r with j | v
  · simp [parametricRadial, radialAssignment, augmentedRadialComplex,
      augmentedRadialInt]
  · by_cases hp : p.1 = i ∧ p.2 = v <;>
      simp [parametricRadial, augmentedRadialComplex, augmentedRadialInt, hp]

/-- A constant certificate times the actual polynomial radial matrix
provides a square determinant condition sufficient for independence. -/
noncomputable def radialPolynomialMinor {I : Type*} (s : I)
    (n h : ℕ) (i : Fin 8)
    (C : Matrix (Fin (8*n-h) ⊕ Fin n) (Fin 8 × Fin n) F) :
    Matrix (Fin (8*n-h) ⊕ Fin n) (Fin (8*n-h) ⊕ Fin n)
      (MvPolynomial (ProductVariable I) ℂ) :=
  ((integralRepresentative C).map (Int.castRingHom ℂ)).map MvPolynomial.C *
    (parametricRadial s n h i).transpose

theorem radialPolynomialMinor_witness {I : Type*} (s : I)
    (n h seed : ℕ) (i : Fin 8)
    (C : Matrix (Fin (8*n-h) ⊕ Fin n) (Fin 8 × Fin n) F)
    (hc : C * (augmentedRadial n h seed i).transpose = 1) :
    ((radialPolynomialMinor s n h i C).map
      (MvPolynomial.eval (radialAssignment n seed))).det ≠ 0 := by
  have hh := complex_augmented_composite_det n h seed i C hc
  simpa [radialPolynomialMinor, Matrix.map_mul, Matrix.transpose_map,
    parametricRadial_replay, augmentedRadialComplex, Matrix.map_map,
    RingHom.comp_apply] using hh

#print axioms parametricRadial_replay
#print axioms radialPolynomialMinor_witness

end RectangularH3.ElevenCore
