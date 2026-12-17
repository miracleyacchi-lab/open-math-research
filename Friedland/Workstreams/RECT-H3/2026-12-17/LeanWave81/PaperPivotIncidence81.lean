import PaperLocalizedPivot81

/-! Explicit elimination for a fixed pivot stratum of a polynomial
incidence. Every actual solution on the pivot open is covered. -/
namespace RectangularH3.Paper
open Matrix MvPolynomial
open scoped Matrix
universe u
variable {K I P F : Type u} [Field K] [Fintype P] [DecidableEq P] [Fintype F]

noncomputable def pivotImage81 (A : Matrix P P (MvPolynomial I K))
    (B : Matrix P F (MvPolynomial I K)) (free : F → MvPolynomial I K) :
    P ⊕ F → Principal80 A.det :=
  Sum.elim (localPivot81 A B free) (fun j => algebraMap _ _ (free j))

theorem incidence_image81 (A : Matrix P P (MvPolynomial I K))
    (B : Matrix P F (MvPolynomial I K)) (free : F → MvPolynomial I K)
    (x : I → K) (h : aeval x A.det ≠ 0) (u : P → K)
    (hz : A.map (aeval x) *ᵥ u + B.map (aeval x) *ᵥ (aeval x ∘ free) = 0) :
    specialize80 A.det x h ∘ pivotImage81 A B free = Sum.elim u (aeval x ∘ free) := by
  have hd : (A.map (aeval x)).det ≠ 0 := by
    let ev : MvPolynomial I K →ₐ[K] K := aeval x
    intro hz
    exact h ((ev.toRingHom.map_det A).trans hz)
  have hu := (pivot_chart_iff80 (A.map (aeval x)) (B.map (aeval x)) hd u
    (aeval x ∘ free)).mp hz
  funext j
  cases j with
  | inl j =>
    change specialize80 A.det x h (localPivot81 A B free j) = u j
    rw [localPivot_specializes81, ← hu]
  | inr j =>
    exact specialize_poly81 A.det (free j) x h

theorem thin_pivot_incidence81 [Fintype I] (A : Matrix P P (MvPolynomial I K))
    (B : Matrix P F (MvPolynomial I K)) (free : F → MvPolynomial I K)
    (hA : A.det ≠ 0) (hdim : Fintype.card I < Fintype.card P + Fintype.card F) :
    ∃ p : MvPolynomial (P ⊕ F) K, p ≠ 0 ∧
      ∀ (x : I → K) (_h : aeval x A.det ≠ 0) (u : P → K),
        A.map (aeval x) *ᵥ u + B.map (aeval x) *ᵥ (aeval x ∘ free) = 0 →
        aeval (Sum.elim u (aeval x ∘ free)) p = 0 := by
  have hd : Fintype.card I < Fintype.card (P ⊕ F) := by
    simpa only [Fintype.card_sum] using hdim
  obtain ⟨p,hp,hz⟩ := thin_principal80 A.det hA (pivotImage81 A B free) hd
  refine ⟨p,hp,fun x hx u hu => ?_⟩
  rw [← incidence_image81 A B free x hx u hu]
  exact hz x hx

#print axioms thin_pivot_incidence81
end RectangularH3.Paper
