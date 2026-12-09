import ResearchVerification.Friedland.TripleSecantGeometry

/-! Archived, uncompiled interface for the first-conciseness proof.
The finite actual support detector is a hypothesis here, not an axiom.
See PROOF.md for the star and matching constructions. -/
namespace ResearchVerification.Friedland.SquareH2.LostSupport

open TripleOwnConormal TripleSecantGeometry
open scoped BigOperators
variable {m E : Nat}

noncomputable def coeff (s : Fin m → ℂ) (F : Tensor (Fin m))
    (i j : Fin m) : ℂ :=
  if i = j then 0 else F (2,i,j) / (s j - s i)

theorem cell_rep (s t : Fin m → ℂ) (F : Tensor (Fin m))
    (hs : Function.Injective s) (hF : Conditions s t F)
    (l : Fin 3) (i j : Fin m) :
    F (l,i,j) = coeff s F i j * line s t i j l := by
  classical
  by_cases hij : i = j
  · subst j
    simp [coeff,hF.1]
  · have hn : s j - s i ≠ 0 :=
      sub_ne_zero.mpr (fun h => hij (hs h).symm)
    rw [coeff,if_neg hij,div_mul_eq_mul_div]
    apply (eq_div_iff hn).mpr
    rw [mul_comm (F (l,i,j)) (s j-s i)]
    exact scaled_cell s t F hF i j l

theorem coeff_zero_outside (s t : Fin m → ℂ) (F : Tensor (Fin m))
    (hF : Conditions s t F) (x : Fin 3 → ℂ)
    (hQ : contraction F x = 0) (i j : Fin m)
    (hnot : (i,j) ∉ lostCells s t x) : coeff s F i j = 0 := by
  classical
  by_cases hij : i = j
  · simp [coeff,hij]
  · have hn : secantEval s t x i j ≠ 0 := by
      intro hz
      exact hnot ((mem_lostCells s t x i j).mpr ⟨hij,hz⟩)
    rw [coeff,if_neg hij,recover_last s t F hF x i j hn,hQ]
    simp

/-- Literal radial equations plus a support detector imply that the
first contraction is injective on every nonzero conormal. -/
theorem first_concise_of_detector (s t : Fin m → ℂ)
    (hs : Function.Injective s)
    (Y Z : Fin E → Fin m → ℂ)
    (hdet : ∀ x : Fin 3 → ℂ, x ≠ 0 →
      ∀ f : Fin m → Fin m → ℂ,
        (∀ i j, (i,j) ∉ lostCells s t x → f i j = 0) →
        (∀ r l, (∑ i, ∑ j, f i j * line s t i j l * Y r i * Z r j)=0) →
        f = 0)
    (F : Tensor (Fin m)) (hF : Conditions s t F)
    (hrad : ∀ (r : Fin E) (l : Fin 3),
      (∑ i, ∑ j, F (l,i,j)*Y r i*Z r j)=0)
    (x : Fin 3 → ℂ) (hx : x ≠ 0)
    (hQ : contraction F x=0) : F=0 := by
  have hz : coeff s F = 0 := hdet x hx (coeff s F)
    (fun i j hn => coeff_zero_outside s t F hF x hQ i j hn) (by
      intro r l
      simpa only [← cell_rep s t F hs hF] using hrad r l)
  funext q
  obtain ⟨l,i,j⟩ := q
  rw [cell_rep s t F hs hF l i j,hz]
  simp

#print axioms cell_rep
#print axioms coeff_zero_outside
#print axioms first_concise_of_detector
end ResearchVerification.Friedland.SquareH2.LostSupport
