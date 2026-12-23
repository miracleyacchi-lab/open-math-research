import EvenDivisorTwoConditions1302
namespace RectangularH3.EvenDivisor
open Matrix
open scoped BigOperators Matrix

/-- The two value rows used at a point in V24 §6.160. A genuine
nonzero coordinate minor supplies the quotient map onto both values. -/
theorem two_value_rows_surj1405 {k : ℕ} (u v : Fin k→ℂ)
    (i j : Fin k) (h : u i*v j-u j*v i≠0) :
    Function.Surjective (Matrix.mulVecLin (fun (a:Fin 2) (b:Fin k) => if a=0 then u b else v b)) := by
  classical
  intro z
  let det := u i*v j-u j*v i
  have hd : det≠0 := h
  let c := (v j*z 0-u j*z 1)/det
  let e := (u i*z 1-v i*z 0)/det
  refine ⟨Pi.single i c + Pi.single j e,?_⟩
  ext a
  fin_cases a
  · change dotProduct (fun b => if (0:Fin 2)=0 then u b else v b)
      (Pi.single i c + Pi.single j e)=z 0
    simp only [dotProduct_add, dotProduct_single]
    dsimp [c,e,det] at *
    field_simp; ring
  · change dotProduct (fun b => if (1:Fin 2)=0 then u b else v b)
      (Pi.single i c + Pi.single j e)=z 1
    simp only [show (1:Fin 2)≠0 by decide,if_false,dotProduct_add,dotProduct_single]
    calc
      _=(z 1*det)/det := by dsimp [c,e,det];ring
      _=z 1 := mul_div_cancel_right₀ _ hd

/-- Actual two usual conditions on a pair of current value vectors.
Every nonzero pencil combination is onto before the two-value quotient,
so the same y makes the two output rows independent. -/
theorem ordinary_pair_minor1405 {V : Type*} [AddCommGroup V] [Module ℂ V]
    {k : ℕ} (P Q : V→ₗ[ℂ] (Fin k→ℂ))
    (hP : Function.Surjective P)
    (hp : ∀ c : ℂ,Function.Surjective (Q-c • P))
    (u v : Fin k→ℂ) (i j : Fin k) (h : u i*v j-u j*v i≠0) :
    ∃ y : V, dotProduct u (P y)*dotProduct v (Q y) -
      dotProduct v (P y)*dotProduct u (Q y)≠0 := by
  let A : Matrix (Fin 2) (Fin k) ℂ := fun a b=>if a=0 then u b else v b
  have hA : Function.Surjective A.mulVecLin := two_value_rows_surj1405 u v i j h
  have hs (c : ℂ) : Function.Surjective (A.mulVecLin.comp Q - c • A.mulVecLin.comp P) := by
    have he : A.mulVecLin.comp Q - c • A.mulVecLin.comp P =
        A.mulVecLin.comp (Q-c • P) := by
      ext x a
      simp [Matrix.mulVec_sub,Matrix.mulVec_smul]
    rw [he]
    exact hA.comp (hp c)
  obtain ⟨y,hy⟩:=exists_two_conditions_independent1302
    (A.mulVecLin.comp P) (A.mulVecLin.comp Q) (hA.comp hP) hs
  refine ⟨y,?_⟩
  change (A *ᵥ P y) 0*(A *ᵥ Q y) 1-(A *ᵥ P y) 1*(A *ᵥ Q y) 0≠0 at hy
  simpa [A,Matrix.mulVec] using hy

#print axioms two_value_rows_surj1405
#print axioms ordinary_pair_minor1405
end RectangularH3.EvenDivisor
