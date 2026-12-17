import PaperChartIndependent82
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-! Count a generic base record together with coordinates independent over
that record field. -/
namespace RectangularH3.Paper
open MvPolynomial
universe u
variable {K A B S : Type u} [Field K]
    [CommRing S] [Algebra K S]

section Tower
variable {W : Type u} [CommRing W] [Algebra K W] [Algebra S W] [IsScalarTower K S W]

theorem independence_base_fibre82 {base : A → S} {moving : B → W}
    (hBase : AlgebraicIndependent K base) (hMov : AlgebraicIndependent S moving) :
    AlgebraicIndependent K (Sum.elim (algebraMap S W ∘ base) moving) := by
  have h := hBase.sumElim_comp hMov
  have he : Sum.elim (algebraMap S W ∘ base) moving =
      Sum.elim moving (algebraMap S W ∘ base) ∘ Equiv.sumComm A B := by
    funext i
    cases i <;> rfl
  rw [he]
  exact h.comp _ (Equiv.sumComm A B).injective
end Tower

#print axioms independence_base_fibre82
end RectangularH3.Paper
