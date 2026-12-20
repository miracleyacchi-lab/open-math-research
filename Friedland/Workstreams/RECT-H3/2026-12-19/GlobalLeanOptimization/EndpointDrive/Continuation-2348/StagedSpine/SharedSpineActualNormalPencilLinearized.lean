import SharedSpineActualMaximalMark

namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap Polynomial

/-- All marks move using the prescribed literal first jets. This is
the actual original three-arm normal-row family, with no reindexing. -/
noncomputable def actual_all_mark_normal_pencil {a b c r : ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (ρ : Fin r → Vel a b) (w : Fin r → Fin c → ℂ) :
    Matrix (RawArm a b c r) (RawIndex a b c) ℂ[X] :=
  actualNormalRows (fun s i => pencilValue (x s i) ((ρ s).1 i))
    (fun s j => pencilValue (y s j) ((ρ s).2 j))
    (fun s k => pencilValue (z s k) (w s k))

/-- Evaluation of the actual linearized normal row in the original
coordinates: no differentiation of a detached rank proxy. -/
theorem actual_all_mark_normal_pencil_linearized {a b c r : ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (ρ : Fin r → Vel a b) (w : Fin r → Fin c → ℂ)
    (N₀ N₁ : RawIndex a b c → ℂ)
    (hR : ∀ (s : Fin r) (u : Fin c → ℂ), rawNormal N₁ u (radial (x s) (y s)) +
      rawNormal N₀ u (pairD (x s) (ρ s).1 (y s) (ρ s).2) = 0)
    (hP : ∀ (s : Fin r) (τ : Vel a b),
      (rawNormal N₁ (z s) + rawNormal N₀ (w s)) (pairD (x s) τ.1 (y s) τ.2) +
      rawNormal N₀ (z s) (pairD (ρ s).1 τ.1 (ρ s).2 τ.2) = 0) :
    let A := actual_all_mark_normal_pencil x y z ρ w
    A.map (Polynomial.evalRingHom 0) *ᵥ N₁ +
      A.map (fun p => p.coeff 1) *ᵥ N₀ = 0 := by
  classical
  have hC1 (u : ℂ) : (Polynomial.C u).coeff 1 = 0 := by simp
  funext row
  rcases row with ⟨s, i | j | k⟩
  · have h := hP s ⟨Pi.single i 1,0⟩
    simp only [LinearMap.add_apply,rawNormal_apply] at h
    change (∑ I : RawIndex a b c, _ * N₁ I) + (∑ I : RawIndex a b c, _ * N₀ I) = 0
    refine Eq.trans ?_ h
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    rintro ⟨u,v,t⟩ _
    by_cases hu : i = u
    · simp [actual_all_mark_normal_pencil,actualNormalRows,pencilValue,coeff_one_mul_complex,
        hC1,hu,eq_comm,pairD]
      ring
    · simp [actual_all_mark_normal_pencil,actualNormalRows,pencilValue,hu,eq_comm,pairD]
  · have h := hP s ⟨0,Pi.single j 1⟩
    simp only [LinearMap.add_apply,rawNormal_apply] at h
    change (∑ I : RawIndex a b c, _ * N₁ I) + (∑ I : RawIndex a b c, _ * N₀ I) = 0
    refine Eq.trans ?_ h
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    rintro ⟨u,v,t⟩ _
    by_cases hv : j = v
    · simp [actual_all_mark_normal_pencil,actualNormalRows,pencilValue,coeff_one_mul_complex,
        hC1,hv,eq_comm,pairD]
      ring
    · simp [actual_all_mark_normal_pencil,actualNormalRows,pencilValue,hv,eq_comm,pairD]
  · have h := hR s (Pi.single k 1)
    simp only [rawNormal_apply] at h
    change (∑ I : RawIndex a b c, _ * N₁ I) + (∑ I : RawIndex a b c, _ * N₀ I) = 0
    refine Eq.trans ?_ h
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    rintro ⟨u,v,t⟩ _
    by_cases ht : k = t
    · simp [actual_all_mark_normal_pencil,actualNormalRows,pencilValue,coeff_one_mul_complex,
        hC1,ht,eq_comm,radial,pairD]
      ring
    · simp [actual_all_mark_normal_pencil,actualNormalRows,pencilValue,ht,eq_comm,radial,pairD]

#print axioms actual_all_mark_normal_pencil_linearized
end RectangularH3.SharedSpine.Literal
