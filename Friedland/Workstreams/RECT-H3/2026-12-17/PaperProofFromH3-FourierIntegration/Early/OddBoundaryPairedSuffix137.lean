import OddBoundaryInternal137
import Mathlib.Tactic.FinCases

/-! All rows past the first five in the BOUNDARY 2-block are killed by
literal exterior marks with a sum of two first basis vectors and a
single third basis vector. The row layout is 5 + 2*n; no width bound. -/
namespace RectangularH3.OddBoundary137

/-- The exact action of the exterior second-factor arm whose first
vector is a sum of the two paired basis vectors. -/
def PairedSuffixTests {D : Type*} {n : ℕ}
    (U : (Fin 5 ⊕ (Fin n × Fin 2)) → ℂ × ℂ)
    (f : (Fin 5 ⊕ (Fin n × Fin 2)) → D → ℂ) : Prop :=
    ∀ p z, let x := U (.inr (p,0)); let y := U (.inr (p,1));
      let a := f (.inr (p,0)) z; let b := f (.inr (p,1)) z;
      x.1*a+y.1*b=0 ∧ x.2*a+y.2*b=0

theorem paired_suffix_iff_zero {D : Type*} {n : ℕ}
    {U : (Fin 5 ⊕ (Fin n × Fin 2)) → ℂ × ℂ}
    {f : (Fin 5 ⊕ (Fin n × Fin 2)) → D → ℂ}
    (nd : ∀ p : Fin n, let x := U (.inr (p,0)); let y := U (.inr (p,1));
      x.1*y.2-x.2*y.1 ≠ 0) :
    PairedSuffixTests U f ↔ ∀ p i z, f (.inr (p,i)) z=0 := by
  constructor
  · intro h p i z
    have hz := two_form_zero (nd p) (h p z).1 (h p z).2
    fin_cases i
    · exact hz.1
    · exact hz.2
  · intro h p z
    simp [h p 0 z,h p 1 z]

#print axioms paired_suffix_iff_zero
end RectangularH3.OddBoundary137
