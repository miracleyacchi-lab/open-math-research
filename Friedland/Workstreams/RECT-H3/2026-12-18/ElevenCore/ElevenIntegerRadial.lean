import ElevenRadialCertificates
import ElevenIntegralLift

namespace RectangularH3.ElevenCore

def firstInt (n s j u : ℕ) : ℤ :=
  ((coordinates ((8+n)*(j+1)) s)[(8+n)*j+u]?.getD 0 : ℕ)

def secondInt (n s j v : ℕ) : ℤ :=
  ((coordinates ((8+n)*(j+1)) s)[(8+n)*j+8+v]?.getD 0 : ℕ)

theorem firstInt_mod (n s j u : ℕ) :
    (firstInt n s j u : F) = first n s j u := by
  simp [firstInt, first, coord]

theorem secondInt_mod (n s j v : ℕ) :
    (secondInt n s j v : F) = second n s j v := by
  simp [secondInt, second, coord]

def augmentedRadialInt (n h seed : ℕ) (i : Fin 8) :
    Matrix (Fin (8*n-h) ⊕ Fin n) (Fin 8 × Fin n) ℤ :=
  fun r p =>
    match r with
    | .inl j => firstInt n seed j.val p.1.val * secondInt n seed j.val p.2.val
    | .inr v => if p.1 = i ∧ p.2 = v then 1 else 0

theorem augmentedRadialInt_mod (n h seed : ℕ) (i : Fin 8) :
    (augmentedRadialInt n h seed i).map (Int.castRingHom F) =
      augmentedRadial n h seed i := by
  ext r p
  cases r with
  | inl j =>
    simp [augmentedRadialInt, augmentedRadial, firstInt_mod, secondInt_mod]
  | inr v =>
    by_cases hp : p.1 = i ∧ p.2 = v <;>
      simp [augmentedRadialInt, augmentedRadial, hp]

/-- Lift a rectangular modular left-inverse certificate by lifting both
factors and taking the determinant of their square composite. -/
theorem complex_augmented_composite_det
    (n h seed : ℕ) (i : Fin 8)
    (C : Matrix (Fin (8*n-h) ⊕ Fin n) (Fin 8 × Fin n) F)
    (hc : C * (augmentedRadial n h seed i).transpose = 1) :
    (((integralRepresentative C) *
      (augmentedRadialInt n h seed i).transpose).map (Int.castRingHom ℂ)).det ≠ 0 := by
  apply complex_det_ne_zero_of_mod
  have hm : ((integralRepresentative C *
      (augmentedRadialInt n h seed i).transpose).map (Int.castRingHom F)) = 1 := by
    rw [Matrix.map_mul, integralRepresentative_mod]
    rw [← Matrix.transpose_map, augmentedRadialInt_mod]
    exact hc
  rw [hm, Matrix.det_one]
  exact one_ne_zero

#print axioms complex_augmented_composite_det

end RectangularH3.ElevenCore
