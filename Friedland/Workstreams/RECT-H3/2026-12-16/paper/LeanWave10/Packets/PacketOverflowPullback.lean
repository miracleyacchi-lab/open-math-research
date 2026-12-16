import PacketOverflowChart
import Mathlib.Algebra.MvPolynomial.Monad

namespace RectangularH3.Packet.Overflow
open MvPolynomial

/-- A projected minor does certify an open in the original label variables,
provided the explicit polynomial coordinate projection is onto. -/
theorem chart_pullback {V W : Type*} (F : V → MvPolynomial W ℂ)
    (hs : Function.Surjective (fun p : W → ℂ => fun i => eval p (F i)))
    {A : (V → ℂ) → Prop} (h : Chart A) :
    Chart (fun p : W → ℂ => A (fun i => eval p (F i))) := by
  obtain ⟨P,hP,hA⟩ := h
  have he (p : W → ℂ) : eval p (bind₁ F P) = eval (fun i => eval p (F i)) P := by
    simpa only [aeval_eq_eval] using (aeval_bind₁ p F P)
  refine ⟨bind₁ F P, ?_, fun p hp => hA _ (he p ▸ hp)⟩
  obtain ⟨v,hv⟩ := ResearchVerification.Friedland.BoundedGrid.Grid.nonvanishing
      P P.totalDegree hP le_rfl
  obtain ⟨p,hp⟩ := hs (fun i => ((v i).val : ℂ))
  intro hz
  have he' := he p
  change (fun i => eval p (F i)) = (fun i => ((v i).val : ℂ)) at hp
  rw [hz,map_zero,hp] at he'
  exact hv he'.symm

#print axioms chart_pullback
end RectangularH3.Packet.Overflow
