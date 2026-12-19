import CoreFanWeightedFlagMatrix382
import CoreFanWeightedKernelArc381

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial RectangularH3.Contact
open scoped Matrix

/-- One common seed has polynomial extensions for the outer contact flag
and for every literal labelled intersection, on the very same arc. -/
theorem fan_weighted_arc_sections388 {a b c r d : ℕ} {σ : Type*}
    (e : Arm293 a b c r → σ)
    (B : Matrix (Fin d) (Fin a × Fin b) (MvPolynomial σ ℂ)) :
    Generic (fun x : σ → ℂ =>
      ∀ (q : σ → Polynomial ℂ), (fun j => (q j).eval 0)=x →
        ∀ g : Fin a × Fin b → ℂ,
        (B.map (eval x))*ᵥg=0 →
        ∃ G : Fin a × Fin b → Polynomial ℂ,
          (fun j => (G j).eval 0)=g ∧
          (B.map (eval₂Hom Polynomial.C q))*ᵥG=0 ∧
          ∀ i : Fin r, ((fanWeightedFlagStack382 e B i).map (eval x))*ᵥg=0 →
            ∃ Gi : Fin a × Fin b → Polynomial ℂ,
              (fun j => (Gi j).eval 0)=g ∧
              ((fanWeightedFlagStack382 e B i).map (eval₂Hom Polynomial.C q))*ᵥGi=0) := by
  apply ((fan_weighted_generic_kernel_arc381 B).and
    (generic_forall (fun i => fan_weighted_generic_kernel_arc381
      (fanWeightedFlagStack382 e B i)))).mono
  intro x hx q hq g hg
  obtain ⟨G,hG,hBG⟩ := hx.1 q hq g hg
  exact ⟨G,hG,hBG,fun i hi => hx.2 i q hq g hi⟩

#print axioms fan_weighted_arc_sections388
end RectangularH3.FortyEight.SmallWide
