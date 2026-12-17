import PaperPrincipalChart80
import Mathlib.Data.Fintype.Sum

/-! The incidence bound includes both the base record and any independent
coordinates of the moving family. This makes the required generic-fibre
lower bound an explicit algebraic independence requirement. -/
namespace RectangularH3.Paper
open MvPolynomial
universe u
variable {K I A B : Type u} [Field K] [Fintype I] [Fintype A] [Fintype B]

theorem principal_independent_card82 (D : MvPolynomial I K)
    (f : A → Principal80 D) (g : B → Principal80 D)
    (x : I → K) (hx : aeval x D ≠ 0)
    (hi : AlgebraicIndependent K (specialize80 D x hx ∘ Sum.elim f g)) :
    Fintype.card A + Fintype.card B ≤ Fintype.card I := by
  by_contra! h
  have hD : D ≠ 0 := by
    intro z
    exact hx (by rw [z,map_zero])
  have hc : Fintype.card I < Fintype.card (A ⊕ B) := by
    simpa only [Fintype.card_sum] using h
  obtain ⟨p,hp,hf⟩ := thin_principal80 D hD (Sum.elim f g) hc
  exact hp ((algebraicIndependent_iff.mp hi) p (hf x hx))

#print axioms principal_independent_card82
end RectangularH3.Paper
