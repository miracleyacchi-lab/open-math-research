import FourierLiteral129

/-! Final checked connector from supported witnesses for literal batch
minors to one original marked tuple. Geometric existence of the
individual witnesses remains an explicit, unproved hypothesis. -/
namespace RectangularH3.FortyEight.Mixed.Fourier129
open MvPolynomial
noncomputable section
variable {r a b c : ℕ} {ι : Type*} [DecidableEq ι]
variable (owner : Fin r → ι) (slice : Fin c → ι)
variable (d : Fin b)

def chartMinor (s : ι) (rows : BatchCol owner slice s d → BatchRow slice a b s) :
    Poly r a b c :=
  batchMinor owner slice s d rows *
    ∏ t : Labels owner s, X (.inl (t.val,.inr d))

theorem eval_chartMinor_ne_zero (s : ι)
    (rows : BatchCol owner slice s d → BatchRow slice a b s) (z : Raw r a b c) :
    eval z (chartMinor owner slice d s rows) ≠ 0 ↔
      eval z (batchMinor owner slice s d rows) ≠ 0 ∧
      ∀ t : Labels owner s, yAt z t.val d ≠ 0 := by
  classical
  simp [chartMinor,Finset.prod_ne_zero_iff]

variable [Fintype ι]
theorem principal_actual_of_literal_batches
    (rows : ∀ s : ι, BatchCol owner slice s d → BatchRow slice a b s)
    (h : ∀ s, ∃ z : Raw r a b c,
      eval (supported owner slice z) (batchMinor owner slice s d (rows s)) ≠ 0 ∧
      ∀ t : Labels owner s, yAt z t.val d ≠ 0) :
    Principal (fun z : Raw r a b c => Function.Injective (codedSecond (supported owner slice z))) := by
  let p (s : ι) := chartMinor owner slice d s (rows s)
  apply principal_coded_supported owner slice p
  · intro s
    obtain ⟨z, hz, hp⟩ := h s
    refine ⟨z,(eval_chartMinor_ne_zero owner slice d s (rows s) _).mpr ⟨hz,?_⟩⟩
    intro t
    exact hp t
  · intro s z hz
    obtain ⟨hm,hp⟩ := (eval_chartMinor_ne_zero owner slice d s (rows s) _).mp hz
    exact batch_injective_of_raw owner slice (supported owner slice z) s d hp
          (raw_test_of_minor owner slice _ s d (rows s) hm)

/-- One actual tuple on which the checked MixedContactStationary
lemma can now be applied. No abstract quotient was selected. -/
theorem actual_coded_of_literal_batches
    (rows : ∀ s : ι, BatchCol owner slice s d → BatchRow slice a b s)
    (h : ∀ s, ∃ z : Raw r a b c,
      eval (supported owner slice z) (batchMinor owner slice s d (rows s)) ≠ 0 ∧
      ∀ t : Labels owner s, yAt z t.val d ≠ 0) :
    ∃ z : Raw r a b c, Function.Injective (codedSecond z) := by
  obtain ⟨z,hz⟩ := (principal_actual_of_literal_batches owner slice d rows h).nonempty
  exact ⟨supported owner slice z,hz⟩

/-- The same true relation at that actual tuple is consumed by the
previously checked first-projective-velocity lemma. -/
theorem first_witness_from_literal_batches
    (rows : ∀ s : ι, BatchCol owner slice s d → BatchRow slice a b s)
    (h : ∀ s, ∃ z : Raw r a b c,
      eval (supported owner slice z) (batchMinor owner slice s d (rows s)) ≠ 0 ∧
      ∀ t : Labels owner s, yAt z t.val d ≠ 0) :
    ∃ z : Raw r a b c, ∀ u : Velocity r a b c → ℂ,
      ((rawJac r a b c).map (eval z)).mulVec u = 0 →
      (∃ i, (allRadials z).mkQ (actual z i u) ≠ 0) →
      ∃ t, (fun i => u (t,.inl i)) ∉ Submodule.span ℂ {xAt z t} := by
  obtain ⟨z,hz⟩ := actual_coded_of_literal_batches owner slice d rows h
  exact ⟨z,fun u hu hpair => first_witness_of_codedSecond z hz u hu hpair⟩

#print axioms first_witness_from_literal_batches
#print axioms principal_actual_of_literal_batches
#print axioms actual_coded_of_literal_batches
end
end RectangularH3.FortyEight.Mixed.Fourier129
