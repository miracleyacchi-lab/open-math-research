import CoreFanWeightedSelectedFreeze385
import CoreFanActualFlagWidth320

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial
open scoped Matrix Polynomial
noncomputable section
variable {a b c r : ℕ} {J : Type*}
local notation "A" => Arm293 a b c r

/-- The common form section annihilates each literal moving radial
identically, using containment of the original radial span in contact. -/
theorem fan_weighted_radial_annihilation386 (x : A ⊕ J → ℂ)
    (o i : Fin r) (v : Fin b → ℂ) (D : MvPolynomial (A ⊕ J) ℂ)
    (hD : eval x D≠0)
    (f : Fiber293 a b c → MvPolynomial (A ⊕ J) ℂ)
    (g : Fin a × Fin b → Polynomial ℂ)
    (hg : ∀ s : ℂ,
      let z := fun j => (fanWeightedOutsideArc384 x o v j).eval s
      eval z D≠0 →
        dotProductEquiv ℂ (Fin a × Fin b) (fun j => (g j).eval s) ∈
          (extendedContact308 Sum.inl f z).dualAnnihilator) :
    g ⬝ᵥ (fun p =>
      fanWeightedOutsideArc384 x o v (.inl (i,.inl p.1)) *
      fanWeightedOutsideArc384 x o v (.inl (i,.inr (.inl p.2))))=0 := by
  let q := fanWeightedOutsideArc384 x o v
  apply fan_weighted_regular_arc_zero383 (fun z => eval z D≠0) D (fun _ h => h) q
  · rw [show (fun j => (q j).eval 0)=x from fan_weighted_outside_arc_base384 x o v]
    exact hD
  intro s hs
  let z := fun j => (q j).eval s
  have hm : literalRadial302 (z ∘ Sum.inl) i ∈ extendedContact308 Sum.inl f z :=
    fan_actual_contact_contains_radial320 Sum.inl f z (Submodule.subset_span ⟨i,rfl⟩)
  have he := ( (Submodule.mem_dualAnnihilator _).mp (hg s hs)) _ hm
  change (fun j => (g j).eval s) ⬝ᵥ literalRadial302 (z ∘ Sum.inl) i=0 at he
  simpa only [dotProduct, Polynomial.eval_finsetSum, Polynomial.eval_mul, z, q,
    literalRadial302,literalMarkOf294,Function.comp_apply,mul_assoc] using he

#print axioms fan_weighted_radial_annihilation386
end
end RectangularH3.FortyEight.SmallWide
