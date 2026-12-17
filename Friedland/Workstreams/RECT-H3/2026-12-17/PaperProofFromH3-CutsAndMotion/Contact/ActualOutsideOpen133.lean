import ActualSingletonOpen133
import ActualOutsideRank133

/-! On the same true contact open, the outside code has the expected
rank whenever the actual contact dimension supplies enough excess
selected labels. No uniform/full-spark assumption is included here. -/
namespace RectangularH3.FortyEight.Mixed
open Matrix MvPolynomial Module Submodule
open scoped BigOperators
noncomputable section
variable {a b c k N ρ : ℕ}

theorem strict_actual_outside_open133 (h : Strict a b c) (hc : L a b < c)
    (hfail : ¬ GridSpan a b c (expected a b c))
    (hex : ActualFirstWord132 (expected a b c) a b c)
    (s : Fin k ↪ Fin (expected a b c)) (out : Fin N ↪ Fin (expected a b c))
    (hcover : Set.range out = (Set.range s)ᶜ) (hb : 2*(k-1) < b) :
    ∃ (w : Word133 (expected a b c) a b c) (T : ConormalWord133 (expected a b c) a b c),
      WordEquivariant133 w ∧ WordInKernel133 w ∧
      (∀ z g, eval (z ∘ markAction a b c g) ∘ T = eval z ∘ T) ∧
      (∀ z, IsConormal133 z (eval z ∘ T)) ∧
      Contact.Generic (fun z => eval z ∘ T ≠ 0 ∧ ContactWordPoint133 w z ∧
        (finrank ℂ (jointProjectedContact133 z (eval z ∘ T)) + ρ ≤ k →
          ρ ≤ finrank ℂ (outsideRelationSpace133 w z s out) ∧
          ∃ C : Fin ρ → Fin N → ℂ, LinearIndependent ℂ C ∧
            ∃ A : Fin ρ → Fin k → ℂ, ∀ e,
              (∑ i, C e i • outsideRadial133 z out i) -
              (∑ l, A e l • selectedLift133 w z s l) ∈ OutsideSelectedRadials133 z s)) := by
  obtain ⟨w,T,hw,hk,hTe,hTk,ho⟩ := strict_actual_singletons133 h hc hfail hex s hb
  have hr := actual_radial_open132 (c := c) (strict_radial_room132 h)
  refine ⟨w,T,hw,hk,hTe,hTk,(ho.and hr).mono ?_⟩
  rintro z ⟨⟨hne,hp,hi⟩,hR⟩
  refine ⟨hne,hp,fun hsize => ⟨?_,?_⟩⟩
  · exact outside_relation_rank133 w z (eval z ∘ T) s out hcover hp (hTk z) hR hi hsize
  · exact actual_outside_independent_coefficients133 w z (eval z ∘ T) s out hcover hp (hTk z) hR hi hsize

#print axioms strict_actual_outside_open133
end
end RectangularH3.FortyEight.Mixed
