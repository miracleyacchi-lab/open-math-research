import ProjectiveRadialActual108
/-! The numerical clauses of PROJECTIVE_RECORD yield actual dominant
records in dimension E after killing the k selected rank-one products. -/
namespace RectangularH3.Projective
open Matrix
noncomputable section

def ProjectiveDescended (K : Type*) [Field K] (a b k E : ℕ) (q : Fin b → ℕ) : Prop :=
    Fintype.card (Σ j, Outside a q j) = a*b-E-k ∧
    ∃ es : Anchor k ↪ Fin b,
    ∃ eb : ∀ j, Outside a q j ⊕ QBlock q j ≃ Axis (Anchor k) (Tail a k),
    ∃ Y : Matrix (Fin b) (Fin b) K, Y.det ≠ 0 ∧
    ∀ f : MvPolynomial
      (Fin E × Retained (radialMarks (L:=Tail a k) es)) K,
      f ≠ 0 → ∃ z ∈ descendedRecordSet es (ownerSel eb) Y (Fin E), MvPolynomial.eval z f ≠ 0

theorem projective_radials_from_dominance {K : Type*} [Field K] [Infinite K]
    {a b k E : ℕ} {q : Fin b → ℕ} (hk : 1 ≤ k)
    (h : ProjectiveDominant K a b k E q) : ProjectiveDescended K a b k E q := by
  classical
  obtain ⟨ho,hw,es,eb,Y,hY,hD⟩ := h
  let e : Anchor k ⊕ Fin E ≃ Outputs (QBlock q) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum,Anchor,Fintype.card_option,Fintype.card_fin,hw]
    omega)
  exact ⟨ho,es,eb,Y,hY,descended_record_dense es (ownerSel eb) Y e hD⟩

theorem projective_record_after_radials_of_P (K : Type*) [Field K] [Infinite K]
    {a b k d E : ℕ} (q : Fin b → ℕ)
    (hk : 3 ≤ k) (hka : k < a) (hab : a ≤ b) (hda : d ≤ a)
    (hpos : ∀ i, 1 ≤ q i) (hq : ∀ i, q i ≤ d) (hE : ∑ j,q j = E+k)
    (hP : ∀ i : Fin b, ∃ p u : {j : Fin b // j ≠ i} → ℕ,
      QuotasP a k d (fun j => q j.val) p u) :
    ProjectiveDescended K a b k E q :=
  projective_radials_from_dominance (by omega)
    (projective_dominant_from_P K q hk hka hab hda hpos hq hE hP)

theorem projective_record_after_radials_of_cuts (K : Type*) [Field K] [Infinite K]
    {a b k d E : ℕ} (q : Fin b → ℕ)
    (hk : 3 ≤ k) (hka : k < a) (hab : a ≤ b) (hd : 2 ≤ d) (hda : d ≤ a)
    (hpos : ∀ i, 1 ≤ q i) (hq : ∀ i, q i ≤ d) (hE : ∑ j,q j = E+k)
    (hc : ∀ i : Fin b, ∃ δ : {j : Fin b // j ≠ i} → ℕ,
      CapacityP a k d (fun j => q j.val) δ) :
    ProjectiveDescended K a b k E q :=
  projective_radials_from_dominance (by omega)
    (dominant_of_record_differential
      (full_record_differential_of_cuts K q hk hka hab hd hda hpos hq hE hc))

#print axioms projective_record_after_radials_of_P
#print axioms projective_record_after_radials_of_cuts
end
end RectangularH3.Projective
