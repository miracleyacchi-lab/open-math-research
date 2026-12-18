import ElevenPrescriptionPullback
import ElevenLocalDensity

namespace RectangularH3.ElevenCore

/-- Only the polynomial test required by the final witness is retained:
a nonempty open scalar family and dense prescription fibers suffice.
No continuous choice of scalar product bases is required. -/
theorem eleven_record_polynomial_witness
    {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (O : Set P) (ho : IsOpen O) (hne : O.Nonempty)
    (T : P → Set Q) (hd : ∀ p ∈ O, Dense (T p))
    (f : P × Q → ℂ) (hf : Continuous f)
    (w : P × Q) (hw : f w ≠ 0)
    (hl : ∀ x : P × Q, ∃ p : Polynomial ℂ, ∀ t : ℂ,
      p.eval t = f (x + t • (w-x))) :
    ∃ p ∈ O, ∃ q ∈ T p, f (p,q) ≠ 0 := by
  obtain ⟨p₀,hp₀⟩ := hne
  have hOpen : IsOpen (O ×ˢ (Set.univ : Set Q)) := ho.prod isOpen_univ
  have hmem : (p₀, (0 : Q)) ∈ O ×ˢ (Set.univ : Set Q) :=
    ⟨hp₀, Set.mem_univ _⟩
  obtain ⟨z,hz,hnz⟩ := local_realization_polynomial_test
    (O ×ˢ (Set.univ : Set Q)) (p₀,0) (hOpen.mem_nhds hmem) f w hw hl
  let U : Set Q := {q | f (z.1,q) ≠ 0}
  have hu : IsOpen U :=
    (isOpen_ne continuous_id continuous_const).preimage
      (hf.comp (continuous_const.prod_mk continuous_id))
  have hzU : z.2 ∈ U := hnz
  have hc : z.2 ∈ closure (T z.1) := hd z.1 hz.1 z.2
  obtain ⟨q,hq,hqt⟩ := (mem_closure_iff_nhds.mp hc) U (hu.mem_nhds hzU)
  exact ⟨z.1,hz.1,q,hqt,hq⟩

/-- Final polynomial selection directly from dense prescription values.
The right inverses may depend on the scalar map; no continuous family
of choices is required. -/
theorem eleven_record_witness_of_prescriptions
    {P Q W : Type*}
    [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (O : Set P) (ho : IsOpen O) (hne : O.Nonempty)
    (T : P → Set Q)
    (hp : ∀ p ∈ O, ∃ (L : Q →L[ℂ] W) (R : W →L[ℂ] Q)
      (S : Set W), (∀ y, L (R y) = y) ∧ Dense S ∧
      (∀ q, L q ∈ S → q ∈ T p))
    (f : P × Q → ℂ) (hf : Continuous f)
    (w : P × Q) (hw : f w ≠ 0)
    (hl : ∀ x : P × Q, ∃ pol : Polynomial ℂ, ∀ t : ℂ,
      pol.eval t = f (x + t • (w-x))) :
    ∃ p ∈ O, ∃ q ∈ T p, f (p,q) ≠ 0 := by
  apply eleven_record_polynomial_witness O ho hne T _ f hf w hw hl
  intro p h
  obtain ⟨L,R,S,hr,hd,hreal⟩ := hp p h
  exact dense_realizations_of_prescriptions L R hr S hd (T p) hreal

end RectangularH3.ElevenCore
