import ProjectiveDescendedWitness142

/-! Exact parameterized link from the existing projective record witness
set to an actual rank-d marked conormal carrying the literal contact
coflag. The reference quotient complement may depend on the witness,
but the polynomial test and record coordinates are preserved. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module
noncomputable section
variable {K H L C R W J : Type*} [Field K] [Infinite K]
  [Fintype H] [Fintype L] [Fintype C] [Fintype R] [Fintype W] [Fintype J]
  [DecidableEq H] [DecidableEq L] [DecidableEq C] [DecidableEq R] [DecidableEq W] [DecidableEq J]
  [Nonempty (H⊕R)] [Nonempty (Axis H L)] [Nonempty C]

omit [Nonempty (H ⊕ R)] [Nonempty (Axis H L)] [Nonempty C] in
theorem concrete_descended_record_rank_d_witness142
    (es : H ↪ C) (Y : Matrix C C K) (hY : Y.det≠0)
    (sel : R ↪ Rim H L C) (e : (H⊕R)⊕W ≃ Rim H L C)
    (d : ℕ) (hRank : ∀ s : MarkedState141 K (H⊕R) (Axis H L) C J, s.jac.rank≤d)
    (b : MarkedState141 K (H⊕R) (Axis H L) C J) (hb : b.good d)
    (record : W × Retained (radialMarks (L:=L) es) → K)
    (hR : record ∈ descendedRecordSet es sel Y W)
    (f : MvPolynomial (W × Retained (radialMarks (L:=L) es)) K)
    (hf : MvPolynomial.eval record f≠0) :
    ∃ (F : NormalizedFrameData142 K (H⊕R) (Axis H L) C W (Retained (radialMarks (L:=L) es)))
      (a : MarkedState141 K (H⊕R) (Axis H L) C J),
      a.good d ∧ CertifiedReferenceFrame142 es Y F ∧ normalizedRecordChart142 F a ∧ MvPolynomial.eval (normalizedRecord142 F a) f≠0 := by
  obtain ⟨F,s,hf0,hCert,hc,hq⟩ := concrete_descended_record_witness142
    (J:=J) es Y hY sel e record hR
  let P : MarkedState141 K (H⊕R) (Axis H L) C J → Prop :=
    fun s => normalizedRecordChart142 F s ∧ MvPolynomial.eval (normalizedRecord142 F s) f≠0
  have hp : PolyOpenTest141 P :=
    cleared_physical_record_open142 _ _ (normalized_record_is_cleared142 F) f
  have hp₀ : P {s with f:=0} := by
    have hS : {s with f:=0}=s := by cases s; simp_all
    rw [hS]
    exact ⟨hc,by rwa [hq]⟩
  obtain ⟨a,ha,hp'⟩ := actual_rank_d_promote_marks_open141 d hRank b hb P hp s hp₀
  exact ⟨F,a,ha,hCert,hp'⟩

theorem actual_projective_descended_contact_dense142
    (es : H ↪ C) (Y : Matrix C C K) (hY : Y.det≠0)
    (sel : R ↪ Rim H L C) (e : (H⊕R)⊕W ≃ Rim H L C)
    (d : ℕ) (hRank : ∀ s : MarkedState141 K (H⊕R) (Axis H L) C J, s.jac.rank≤d)
    (b : MarkedState141 K (H⊕R) (Axis H L) C J) (hb : b.good d)
    (hLong : Fintype.card (Axis H L)+Fintype.card C<Fintype.card J+2)
    (hDef : d+2*Fintype.card (H⊕R) <
      Fintype.card ((H⊕R) × Arms139 (Axis H L) C J))
    (hOutside : Fintype.card (H⊕R)-1 ≤ (Fintype.card (Axis H L)-1)*(Fintype.card C-1))
    (hDense : ∀ f : MvPolynomial (W × Retained (radialMarks (L:=L) es)) K, f≠0 →
      ∃ record ∈ descendedRecordSet es sel Y W, MvPolynomial.eval record f≠0) :
    ∀ f : MvPolynomial (W × Retained (radialMarks (L:=L) es)) K, f≠0 →
    ∃ (F : NormalizedFrameData142 K (H⊕R) (Axis H L) C W (Retained (radialMarks (L:=L) es)))
      (a : MarkedState141 K (H⊕R) (Axis H L) C J),
      a.good d ∧ CertifiedReferenceFrame142 es Y F ∧ normalizedRecordChart142 F a ∧ MvPolynomial.eval (normalizedRecord142 F a) f≠0 ∧
      let R₀ := actualRadialSpan139 a.x a.y
      let T₀ := fun i : H⊕R => (LinearMap.range
        (markerTest140 (a.x i) (a.y i)).transpose.mulVecLin).map R₀.mkQ
      let S := (actualPairContactSum139 a.x a.y a.z a.f).map R₀.mkQ
      let Pflat := (pairSupportPerp139 a.f).map R₀.mkQ
      let Z := S.dualAnnihilator
      let P := Pflat.dualAnnihilator
      let B_i := fun i : H⊕R => T₀ i ⊓ Pflat
      P ≤ Z ∧
        ((conormalMatrix139 a.f).rank < Fintype.card J → P = Z) ∧
        (∀ i : H⊕R, T₀ i ⊓ S = B_i i) ∧
        ∀ i : H⊕R, finrank K ((Z ⊓ (T₀ i).dualAnnihilator) :
          Submodule K (Module.Dual K ((Axis H L × C → K) ⧸ R₀))) +
          (finrank K (T₀ i) - finrank K (B_i i)) = finrank K Z := by
  intro f hf
  obtain ⟨record,hR,hf'⟩ := hDense f hf
  obtain ⟨F,s,hs,hCert,hsPlot,hfPlot⟩ := concrete_descended_record_rank_d_witness142
    (J:=J) es Y hY sel e d hRank b hb record hR f hf'
  let PTest : MarkedState141 K (H⊕R) (Axis H L) C J → Prop :=
    fun a => normalizedRecordChart142 F a ∧ MvPolynomial.eval (normalizedRecord142 F a) f≠0
  have hp : PolyOpenTest141 PTest :=
    cleared_physical_record_open142 _ _ (normalized_record_is_cleared142 F) f
  obtain ⟨a,ha,hPa,hC⟩ := actual_coflag_coordinates_record_open141 d hRank hLong hDef hOutside
    PTest hp s hs ⟨hsPlot,hfPlot⟩
  exact ⟨F,a,ha,hCert,hPa.1,hPa.2,hC⟩

#print axioms concrete_descended_record_rank_d_witness142
#print axioms actual_projective_descended_contact_dense142
end
end RectangularH3.Projective
