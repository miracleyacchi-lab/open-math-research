import EvenDivisorCommonLine1405
import EvenDivisorLineCounting1405
namespace RectangularH3.EvenDivisor
open Matrix
open scoped BigOperators Matrix

/-- Exact exceptional branch of V24 §6.160: when no two-value minor
exists on the current residual solution space, the actual preceding
normal pairs and general-position third factors bound its dimension
by the number of remaining points. No common-line assumption is left. -/
theorem no_two_values_residual_bound1405 {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {k n l N : ℕ} (hk:0<k)
    (D : Submodule ℂ (V →ₗ[ℂ] (Fin k→ℂ)))
    (hV:Module.finrank ℂ V=l) (hdim:2≤Module.finrank ℂ D)
    (hNoTwo : ∀ (F G : D) x i j,F.val x i*G.val x j-F.val x j*G.val x i=0)
    (P Q : W →ₗ[ℂ] (Fin k→ℂ)) (z:Fin n→V) (y:Fin n→W)
    (hTests : ∀ (F : D) j,dotProduct (F.val (z j)) (P (y j))=0 ∧
      dotProduct (F.val (z j)) (Q (y j))=0)
    (hSpan : ∀ T:Finset (Fin n), T.card=(k+1)/2 →
      ∀ u:Fin k→ℂ, (∀ j∈T,dotProduct u (P (y j))=0 ∧ dotProduct u (Q (y j))=0) → u=0)
    (hGP : ∀ T:Finset (Fin n), T.card≤l → LinearIndependent ℂ (fun j:T=>z j.val))
    (hN : l+(k-1)/2≤n+N) :
    Module.finrank ℂ D≤N := by
  obtain ⟨θ,hθ,hline⟩:=solution_space_common_line1405 D hdim hNoTwo
  have hex : ∃ i,θ i≠0 := by
    by_contra! h
    exact hθ (funext h)
  obtain ⟨i,hi⟩:=hex
  exact common_line_previous_point_bound1405 hk D hV θ i hi hline P Q z y hTests hSpan hGP hN
#print axioms no_two_values_residual_bound1405
end RectangularH3.EvenDivisor
