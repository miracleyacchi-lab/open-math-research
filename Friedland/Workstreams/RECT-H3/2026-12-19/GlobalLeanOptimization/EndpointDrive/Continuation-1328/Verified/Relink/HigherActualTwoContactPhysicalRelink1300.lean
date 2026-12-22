import HigherActualTwoContactPivotRelink1300

namespace RectangularH3.LowDeficit
open RectangularH3.FiveCorePoles.Cotangent

variable {I S U W : Type*}
  [Fintype I] [DecidableEq I] [DecidableEq S] [DecidableEq U]
  [AddCommGroup W] [Module ℂ W]

/-- The original cell value, after the same joined quotient: columns of
the scalar record and private core maps share the original row index. -/
def higherTwoPhysicalCell
    (F : (Bool ⊕ I) → (U → ℂ) →ₗ[ℂ] W)
    (C : (Bool ⊕ I) → ((Bool ⊕ S) → ℂ) →ₗ[ℂ] W)
    (p : (Bool ⊕ I) × (Bool ⊕ (S ⊕ U))) : W :=
  match p.2 with
  | .inl j => C p.1 (Pi.single (.inl j) 1)
  | .inr (.inl j) => C p.1 (Pi.single (.inr j) 1)
  | .inr (.inr j) => F p.1 (Pi.single j 1)

/-- The two actual conormals from HIGHER §1 annihilate every column
of the original joint two-contact pivot. No independent tangent sample
or fictitious crossing is used in this implication. -/
theorem higher_two_physical_common_normal
    (F : (Bool ⊕ I) → (U → ℂ) →ₗ[ℂ] W)
    (C : (Bool ⊕ I) → ((Bool ⊕ S) → ℂ) →ₗ[ℂ] W)
    (ell : W →ₗ[ℂ] ℂ)
    (normal : ∀ (b : Bool) x u v, ell (higher_t0_quotient F C
      (higher_t0_pair_tangent (.inl b) (Pi.single (.inl b) 1) x u v)) = 0) :
    ∀ q : TwoContactCells I (S ⊕ U),
      ell (higherTwoPhysicalCell F C (higherTwoContactCell q).val) = 0 := by
  classical
  have h (b : Bool) := (higher_t0_actual_contact_iff F C (.inl b)
    (Pi.single (.inl b) 1) ell).mp (normal b)
  rintro ((⟨b,j|j⟩|⟨i,b⟩)|b)
  · exact (h b).2.1 (Pi.single (.inr j) 1)
  · exact (h b).1 (Pi.single j 1)
  · exact (h b).2.2 (.inr i)
  · exact (h (!b)).2.2 (.inl b)

/-- Consume the nonzero pair pivot on the literal original physical
record, to conclude that the two actual contact annihilators intersect
trivially. This is the no-discount local claim, not the moving-Z bound. -/
theorem higher_two_physical_zero_normal
    {E : ℕ}
    (F : (Bool ⊕ I) → (U → ℂ) →ₗ[ℂ] (Fin E → ℂ))
    (C : (Bool ⊕ I) → ((Bool ⊕ S) → ℂ) →ₗ[ℂ] (Fin E → ℂ))
    (pivot : ∀ ell : (Fin E → ℂ) →ₗ[ℂ] ℂ,
      (∀ q : TwoContactCells I (S ⊕ U),
        ell (higherTwoPhysicalCell F C (higherTwoContactCell q).val) = 0) → ell = 0)
    (ell : (Fin E → ℂ) →ₗ[ℂ] ℂ)
    (normal : ∀ (b : Bool) x u v, ell (higher_t0_quotient F C
      (higher_t0_pair_tangent (.inl b) (Pi.single (.inl b) 1) x u v)) = 0) :
    ell = 0 :=
  pivot ell (higher_two_physical_common_normal F C ell normal)

#print axioms higher_two_physical_zero_normal
end RectangularH3.LowDeficit
