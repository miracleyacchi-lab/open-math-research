import ResearchVerification.Friedland.RectH3.TangentBridge
import ResearchVerification.Friedland.TensorBorderGlue

/-! A modular determinant must be a minor of the literal integer tangent
at the supplied factors. Any prime is allowed, including 1009 used in the
RECT-H3 research replays. No bound on the input integer coordinates is
needed: the existing polynomial grid theorem supplies the official bound. -/
namespace ResearchVerification.Friedland.RectH3

open GroupedCollisionGlue
open scoped BigOperators

def integerTangent {a b c r : ℕ}
    (X : Fin r → Fin a → ℤ) (Y : Fin r → Fin b → ℤ) (Z : Fin r → Fin c → ℤ) :
    Matrix (Row a b c) (Col a b c r) ℤ :=
  fun (i,j,k) (t,s) => match s with
    | .inl h => if h = i then Y t j * Z t k else 0
    | .inr (.inl h) => if h = j then X t i * Z t k else 0
    | .inr (.inr h) => if h = k then X t i * Y t j else 0

theorem integerTangent_cast {a b c r : ℕ}
    (X : Fin r → Fin a → ℤ) (Y : Fin r → Fin b → ℤ) (Z : Fin r → Fin c → ℤ) :
    (integerTangent X Y Z).map (Int.castRingHom ℂ) =
      tangent (fun t i => (X t i : ℂ)) (fun t j => (Y t j : ℂ))
        (fun t k => (Z t k : ℂ)) := by
  ext ⟨i,j,k⟩ ⟨t,s⟩
  rcases s with i' | j' | k'
  · by_cases h : i'=i <;> simp [integerTangent,tangent,Matrix.map_apply,h]
  · by_cases h : j'=j <;> simp [integerTangent,tangent,Matrix.map_apply,h]
  · by_cases h : k'=k <;> simp [integerTangent,tangent,Matrix.map_apply,h]

/-- Any square integer minor nonsingular modulo a prime is nonsingular
over the complex numbers. This argument does not trust a rank count. -/
theorem complex_unit_of_mod_det {Q : Type} [Fintype Q] [DecidableEq Q]
    (p : ℕ) (A : Matrix Q Q ℤ)
    (h : (A.map (Int.castRingHom (ZMod p))).det ≠ 0) :
    IsUnit (A.map (Int.castRingHom ℂ)) := by
  have hA : A.det ≠ 0 := by
    intro he
    apply h
    rw [← RingHom.mapMatrix_apply,← RingHom.map_det,he,map_zero]
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  rw [← RingHom.mapMatrix_apply,← RingHom.map_det]
  change (A.det : ℂ) ≠ 0
  exact_mod_cast hA

/-- Reindex the rows of the real certificate and select literal columns.
The row enumeration is a bijection; repeated columns cannot manufacture
a valid nonsingular certificate. -/
theorem surjective_of_reindexed_minor {Q D I : Type} [Fintype Q]
    [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
    (A : Matrix Q D ℤ) (rows : I ≃ Q) (cols : I → D)
    (h : IsUnit ((A.submatrix rows cols).map (Int.castRingHom ℂ))) :
    Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec := by
  classical
  have hs := Matrix.mulVec_surjective_iff_isUnit.mpr h
  intro T
  obtain ⟨v,hv⟩ := hs (fun i => T (rows i))
  refine ⟨fun d => ∑ i : I, if cols i=d then v i else 0,?_⟩
  funext q
  rw [TensorBorderGlue.mulVec_column_extension]
  have he := congrFun hv (rows.symm q)
  change (∑ j : I, ((A (rows (rows.symm q)) (cols j) : ℤ) : ℂ)*v j) =
    T (rows (rows.symm q)) at he
  change (∑ j : I, (A q (cols j) : ℂ)*v j) = T q
  simpa only [Equiv.apply_symm_apply] using he

theorem bounded_of_actual_minor_unit {a b c r : ℕ} {I : Type}
    [Fintype I] [DecidableEq I]
    (X : Fin r → Fin a → ℤ) (Y : Fin r → Fin b → ℤ) (Z : Fin r → Fin c → ℤ)
    (rows : I ≃ Row a b c) (cols : I → Col a b c r)
    (h : IsUnit (((integerTangent X Y Z).submatrix rows cols).map (Int.castRingHom ℂ))) :
    BoundedWitness a b c r := by
  have hs := surjective_of_reindexed_minor (integerTangent X Y Z) rows cols h
  rw [integerTangent_cast] at hs
  exact bounded_of_surjective _ _ _ hs

theorem bounded_of_modular_minor {a b c r : ℕ} {I : Type}
    [Fintype I] [DecidableEq I] (p : ℕ)
    (X : Fin r → Fin a → ℤ) (Y : Fin r → Fin b → ℤ) (Z : Fin r → Fin c → ℤ)
    (rows : I ≃ Row a b c) (cols : I → Col a b c r)
    (h : (((integerTangent X Y Z).submatrix rows cols).map (Int.castRingHom (ZMod p))).det ≠ 0) :
    BoundedWitness a b c r :=
  bounded_of_actual_minor_unit X Y Z rows cols
    (complex_unit_of_mod_det p _ h)

#print axioms integerTangent_cast
#print axioms complex_unit_of_mod_det
#print axioms surjective_of_reindexed_minor
#print axioms bounded_of_actual_minor_unit
#print axioms bounded_of_modular_minor

end ResearchVerification.Friedland.RectH3
