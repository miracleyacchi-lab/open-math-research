import Results.All

/- Target checkout: constantterm/gln @ 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
   Draft for replay in the built upstream project. Not locally elaborated.
   Import the solution, never Challenge. This projects the clauses only.
   It does not formalize the Euler-factor identification or Erdos 1052. -/
set_option autoImplicit false
noncomputable section
namespace E1052Audit
open CharactersWithLocalConditions (Fld Gal)
open MainClauses.ArithmeticGeometry.Artin

theorem extractedRH : _root_.RiemannHypothesis :=
  Results.riemann_hypothesis_standard_and_pairs.2.2.2.2

theorem extractedArtin : ArtinConjectureAndRiemannHypothesis :=
  Results.artin_type_implies_artin.1.1.2.2.2.2.2.1

def triv (k : Fld) : Gal k →* LocalLanglandsTheory.Mat 1 where
  toFun _ := 1
  map_one' := rfl
  map_mul' _ _ := (one_mul _).symm

theorem trivArtin (k : Fld) [NumberField k] : LocalLanglandsTheory.IsArtin (triv k) := by
  refine ⟨fun g => ?_, k, inferInstance, fun _ _ => rfl⟩
  change (star (1 : LocalLanglandsTheory.Mat 1)) * 1 = 1
  simp

theorem zeroFree (k : Fld) [NumberField k] :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ RankinSelbergTheory.Poly f ∧
    (∀ s : ℂ, 1 / 2 < s.re → f s ≠ 0) ∧
    ∀ s : ℂ, 1 < s.re → HasProd
      (fun v => ((atPlace (trivArtin k) v).InverseLFactor₂ s)⁻¹)
      (f s / (s - 1) ^ Module.finrank ℂ (invariants (triv k))) :=
  (extractedArtin k 1 (triv k) (trivArtin k)).2

#print axioms E1052Audit.extractedRH
#print axioms E1052Audit.extractedArtin
#print axioms E1052Audit.zeroFree
end E1052Audit
end
