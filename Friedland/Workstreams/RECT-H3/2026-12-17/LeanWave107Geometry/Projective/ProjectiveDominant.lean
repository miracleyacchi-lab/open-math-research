import ProjectiveArcRange
import ProjectiveProductLift
import ProjectiveGaugeLegal
import ProjectiveNumerical
/-! The raw chart differential now implies Zariski density of the
unquotiented record of actual rank-one outside marks. -/
namespace RectangularH3.Projective
open Matrix
noncomputable section
set_option linter.unusedSectionVars false
variable {K H L C W R : Type*} [Field K] [Infinite K] [Fintype H] [Fintype L]
  [Fintype C] [Fintype W] [DecidableEq H] [DecidableEq L] [DecidableEq C]
  [DecidableEq W] {O D : C → Type*} [∀ j,Fintype (D j)] [∀ j,DecidableEq (D j)]
  [∀ j,Fintype (O j)]

/-- No tangent bound is hidden here: B's designated columns are products
and Q kills precisely their span, expressed in B-coordinates. -/
def genuineRecordSet (es : H ↪ C) (sel : R ↪ Rim H L C)
    (Y : Matrix C C K) (W : Type*) : Set (W×RecordDomain H L C → K) :=
  { y | ∃ B J G : Matrix (Rim H L C) (Rim H L C) K,
    ∃ Q : Matrix W (Rim H L C) K,
      B*J = 1 ∧ productColumns sel B ∧ Function.Surjective Q.mulVec ∧
      (∀ s, Q *ᵥ (B *ᵥ s) = 0 ↔ ∀ i, i ∉ Set.range sel → s i = 0) ∧
      allowedRows es Y G ∧ (1+G).det ≠ 0 ∧
      ∀ w t, y (w,t) = (Q * ((1 : Matrix (Rim H L C) (Rim H L C) K)+G) *
        recordSection es Y : Matrix W (RecordDomain H L C) K) w t }

theorem regular_is_genuine (es : H ↪ C) (eb : ∀ j,O j⊕D j≃Axis H L)
    (p : ChartInputs H L C K D) (hp : chartGood p) :
    regularRecords (rawChart es eb p).selector (rawChart es eb p).domain
      (productColumns (ownerSel eb)) (allowedRows es p.2.1) ⊆
      genuineRecordSet es (ownerSel eb) p.2.1 (Outputs D) := by
  classical
  rintro y ⟨B,J,G,F,hBJ,hB,hG,hGI,hF,hy⟩
  let S := chartSelector eb p.2.2
  obtain ⟨hS,hker⟩ := selector_onto_and_exact eb p.2.2 hp.2.2
  have hf : IsUnit F := (Matrix.isUnit_iff_isUnit_det F).mpr (isUnit_iff_ne_zero.mpr hF)
  have hJB := mul_eq_one_comm.mp hBJ
  refine ⟨B,J,G,F*(S*J),hBJ,hB,?_,?_,hG,hGI,hy⟩
  · intro r
    obtain ⟨u,hu⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hf) r
    obtain ⟨v,hv⟩ := hS u
    refine ⟨B *ᵥ v,?_⟩
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.mulVec_mulVec _ J B,
      hJB,Matrix.one_mulVec,show S *ᵥ v = u from hv,hu]
  · intro s
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.mulVec_mulVec _ J B,
      hJB,Matrix.one_mulVec]
    have hiff : F *ᵥ (S *ᵥ s) = 0 ↔ S *ᵥ s = 0 := by
      constructor
      · intro hz
        exact (Matrix.mulVec_injective_iff_isUnit.mpr hf) (hz.trans (Matrix.mulVec_zero F).symm)
      · intro hz
        rw [hz,Matrix.mulVec_zero]
    exact hiff.trans (hker s)

theorem genuine_record_dense (es : H ↪ C) (eb : ∀ j,O j⊕D j≃Axis H L)
    (p : ChartInputs H L C K D) (hp : chartGood p)
    (M : Matrix (Rim H L C) (Rim H L C) K)
    (hM : (rawChart es eb p).basis * M = 1)
    (hs : Function.Surjective (actualMatrix (rawChart es eb p) M).mulVec)
    (f : MvPolynomial (Outputs D×RecordDomain H L C) K) (hf : f ≠ 0) :
    ∃ y ∈ genuineRecordSet es (ownerSel eb) p.2.1 (Outputs D), MvPolynomial.eval y f ≠ 0 := by
  classical
  obtain ⟨y,hy,he⟩ := regular_record_dominance (rawChart es eb p) M hM hs
    (productColumns (ownerSel eb)) (allowedRows es p.2.1)
    (genuine_product_arc es eb p)
    (allowedRows_mixed es p.2.1 _ (raw_rows_allowed es eb p)) f hf
  exact ⟨y,regular_is_genuine es eb p hp hy,he⟩

def ProjectiveDominant (K : Type*) [Field K] (a b k E : ℕ) (q : Fin b → ℕ) : Prop :=
    Fintype.card (Σ j, Outside a q j) = a*b-E-k ∧
    Fintype.card (Outputs (QBlock q)) = E+k ∧
    ∃ es : Anchor k ↪ Fin b,
    ∃ eb : ∀ j, Outside a q j ⊕ QBlock q j ≃ Axis (Anchor k) (Tail a k),
    ∃ Y : Matrix (Fin b) (Fin b) K, Y.det ≠ 0 ∧
    ∀ f : MvPolynomial (Outputs (QBlock q) × RecordDomain (Anchor k) (Tail a k) (Fin b)) K,
      f ≠ 0 → ∃ y ∈ genuineRecordSet es (ownerSel eb) Y (Outputs (QBlock q)),
      MvPolynomial.eval y f ≠ 0

theorem dominant_of_record_differential {a b k E : ℕ} {q : Fin b → ℕ}
    (h : FullRecordDifferential K a b k E q) : ProjectiveDominant K a b k E q := by
  obtain ⟨h₁,h₂,es,eb,p,M,hp,hM,hs⟩ := h
  exact ⟨h₁,h₂,es,eb,p.2.1,hp.2.1,genuine_record_dense es eb p hp M hM hs⟩

theorem projective_dominant_from_P (K : Type*) [Field K] [Infinite K]
    {a b k d E : ℕ} (q : Fin b → ℕ)
    (hk : 3 ≤ k) (hka : k < a) (hab : a ≤ b) (hda : d ≤ a)
    (hpos : ∀ i, 1 ≤ q i) (hq : ∀ i, q i ≤ d) (hE : ∑ j,q j = E+k)
    (hP : ∀ i : Fin b, ∃ p u : {j : Fin b // j ≠ i} → ℕ,
      QuotasP a k d (fun j => q j.val) p u) :
    ProjectiveDominant K a b k E q :=
  dominant_of_record_differential (full_record_differential K q hk hka hab hda hpos hq hE hP)

#print axioms genuine_record_dense
#print axioms projective_dominant_from_P
end
end RectangularH3.Projective
