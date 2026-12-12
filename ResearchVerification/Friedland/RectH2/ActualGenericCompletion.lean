import ResearchVerification.Friedland.RectH2.ActualSupportRank
import ResearchVerification.Friedland.RectH2.RegularRightChart

/-! Faithful assembly of 206ad431 §3.2: the actual residual kernel,
the common nonempty regular right chart, simultaneous minimal
support dimensions, actual node/weight permutations, and the
linear Hall–Rado choice of one scalar test at each shared label.

This is the right-chart/scalar-test part of §3.2 only. The common
left interpolation open, subsequent actual tangent gluing, and
other local repair gates are not claimed by this module. -/
namespace ResearchVerification.Friedland.RectH2.ActualGenericCompletion

open Matrix Module WeightedMoments PolynomialRightChart
  ActualSupportRank RegularRightChart MvPolynomial

/-- Equal-sized finite supports are carried to one another by an
actual permutation of the full label set. -/
theorem exists_support_perm {I : Type} [Fintype I]
    (S T : Finset I) (h : S.card=T.card) :
    ∃ σ : Equiv.Perm I, S.map σ.toEmbedding=T := by
  classical
  have he : Fintype.card S=Fintype.card T := by
    simpa only [Fintype.card_coe] using h
  let e : S ≃ T := Fintype.equivOfCardEq he
  have hc : Fintype.card {i : I // i ∉ S} =
      Fintype.card {i : I // i ∉ T} := by
    rw [Fintype.card_subtype_compl (fun i : I => i ∈ S),
      Fintype.card_subtype_compl (fun i : I => i ∈ T),he]
  let ec : {i : I // i ∉ S} ≃ {i : I // i ∉ T} :=
    Fintype.equivOfCardEq hc
  let σ : Equiv.Perm I := (Equiv.sumCompl (fun i : I => i ∈ S)).symm.trans
    ((e.sumCongr ec).trans (Equiv.sumCompl (fun i : I => i ∈ T)))
  refine ⟨σ,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    change σ j ∈ T
    change Equiv.sumCompl (fun i : I => i ∈ T)
      ((e.sumCongr ec) ((Equiv.sumCompl (fun i : I => i ∈ S)).symm j)) ∈ T
    rw [Equiv.sumCompl_symm_apply_of_pos hj]
    exact (e ⟨j,hj⟩).property
  · rw [Finset.card_map,h]

section Actual
variable {G H : Type} [Fintype G] [DecidableEq G]
  [Fintype H] [DecidableEq H]

noncomputable def canonicalColumns (s : G → ℕ) (t : H → ℕ)
    (p : Param t → ℂ) : Nodes t → Residual s t →ₗ[ℂ] (G → ℂ) :=
  columnMap s t (node t p) (canonicalInverse t p)

theorem canonical_support_rank (s : G → ℕ) (t : H → ℕ)
    (p : Param t → ℂ) (hp : eval p (regularPoly t)≠0)
    (S : Finset (Nodes t)) :
    ((supportMatrix s t S).map (eval p)).rank +
      finrank ℂ (SupportDimension.supported (canonicalColumns s t p) S) =
      finrank ℂ (Residual s t) := by
  have hn := ((regular_iff t p).mp hp).1
  have hd : eval p (chartDet t)≠0 := by
    change eval p (chartDet t * nodeGood t)≠0 at hp
    rw [map_mul] at hp
    exact (mul_ne_zero_iff.mp hp).1
  exact actual_support_rank s t p hn (canonicalInverse t p)
    (canonical_left_inverse t p hp) hd S

theorem exists_common_minimum (s : G → ℕ) (t : H → ℕ) :
    ∃ p : Param t → ℂ, eval p (regularPoly t)≠0 ∧
      ∀ q : Param t → ℂ, eval q (regularPoly t)≠0 →
        ∀ S : Finset (Nodes t),
          finrank ℂ (SupportDimension.supported (canonicalColumns s t p) S) ≤
          finrank ℂ (SupportDimension.supported (canonicalColumns s t q) S) := by
  classical
  exact SupportRankBridge.simultaneous_support_minima
    (canonicalColumns s t) (supportMatrix s t)
    (regularPoly t) (regularPoly_nonzero t) (canonical_support_rank s t)

/-- Transport the actual linear column maps, not a free matrix of
coefficients. The input residual space is the same on both sides. -/
theorem canonical_columns_permute (s : G → ℕ) (t : H → ℕ)
    (p : Param t → ℂ) (hp : eval p (regularPoly t)≠0)
    (σ : Equiv.Perm (Nodes t)) :
    canonicalColumns s t (permuteParams t p σ) =
      canonicalColumns s t p ∘ σ := by
  funext n
  apply LinearMap.ext
  intro A
  funext g
  simp only [canonicalColumns,node_permute,canonical_inverse_permute t p hp,
    Function.comp_apply]
  exact congrArg (fun M : Matrix G (Nodes t) ℂ => M g n)
    (RightChartPermutation.actual_diagonal_permute s t (node t p)
      (canonicalInverse t p) A.val σ)

theorem canonical_support_permute (s : G → ℕ) (t : H → ℕ)
    (p : Param t → ℂ) (hp : eval p (regularPoly t)≠0)
    (σ : Equiv.Perm (Nodes t)) (S : Finset (Nodes t)) :
    finrank ℂ (SupportDimension.supported
      (canonicalColumns s t (permuteParams t p σ)) S) =
    finrank ℂ (SupportDimension.supported (canonicalColumns s t p)
      (S.map σ.toEmbedding)) := by
  rw [canonical_columns_permute s t p hp,
    RightChartPermutation.support_finrank_permute]

/-- Every common minimizer has cardinality-symmetric support
dimensions, because the good open is stable under label permutations. -/
theorem minimum_symmetry (s : G → ℕ) (t : H → ℕ)
    (p : Param t → ℂ) (hp : eval p (regularPoly t)≠0)
    (hmin : ∀ q : Param t → ℂ, eval q (regularPoly t)≠0 →
      ∀ S : Finset (Nodes t),
        finrank ℂ (SupportDimension.supported (canonicalColumns s t p) S) ≤
        finrank ℂ (SupportDimension.supported (canonicalColumns s t q) S))
    (S T : Finset (Nodes t)) (hST : S.card=T.card) :
    finrank ℂ (SupportDimension.supported (canonicalColumns s t p) S) =
    finrank ℂ (SupportDimension.supported (canonicalColumns s t p) T) := by
  obtain ⟨σ,hσ⟩ := exists_support_perm S T hST
  obtain ⟨τ,hτ⟩ := exists_support_perm T S hST.symm
  have h₁ := hmin (permuteParams t p σ) (regular_permute t p hp σ) S
  have h₂ := hmin (permuteParams t p τ) (regular_permute t p hp τ) T
  rw [canonical_support_permute s t p hp σ S,hσ] at h₁
  rw [canonical_support_permute s t p hp τ T,hτ] at h₂
  exact le_antisymm h₁ h₂

theorem regular_injective_witness (s : G → ℕ) (t : H → ℕ)
    (hcap : ∀ g h, s g-t h≤3*t h+1) :
    ∃ p : Param t → ℂ, eval p (regularPoly t)≠0 ∧
      ∀ A : Residual s t, (∀ n,canonicalColumns s t p n A=0) → A=0 := by
  obtain ⟨x,hn,hi,V,hV,hdet⟩ := exists_injective_columns s t hcap
  let p : Param t → ℂ := Sum.elim x
    (fun q => EvaluationChart.supportWeights t 0 (Equiv.refl (Nodes t)) q.1 q.2)
  have hV' : V * evaluation t 0 (node t p) (weight t p)=1 := hV
  have hp : eval p (regularPoly t)≠0 := (regular_iff t p).mpr
    ⟨hn,hi,Matrix.det_ne_zero_of_left_inverse hV'⟩
  have hI : V=canonicalInverse t p := canonical_unique t p hp V hV'
  refine ⟨p,hp,?_⟩
  intro A hA
  apply hdet A
  intro n
  rw [hI]
  exact hA n

/-- The empty-support minimum is zero because an actual injective
right chart exists. Joint injectivity therefore holds at the SAME
tuple as every other support minimum. -/
theorem minimum_injective (s : G → ℕ) (t : H → ℕ)
    (hcap : ∀ g h, s g-t h≤3*t h+1)
    (p : Param t → ℂ)
    (hmin : ∀ q : Param t → ℂ, eval q (regularPoly t)≠0 →
      ∀ S : Finset (Nodes t),
        finrank ℂ (SupportDimension.supported (canonicalColumns s t p) S) ≤
        finrank ℂ (SupportDimension.supported (canonicalColumns s t q) S)) :
    ∀ A : Residual s t, (∀ n,canonicalColumns s t p n A=0) → A=0 := by
  obtain ⟨q,hq,hdet⟩ := regular_injective_witness s t hcap
  have H := hmin q hq ∅
  rw [SupportDimension.supported_empty _ hdet,finrank_bot] at H
  have he : SupportDimension.supported (canonicalColumns s t p) ∅=⊥ :=
    Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero H)
  intro A hA
  have hmem : A ∈ SupportDimension.supported (canonicalColumns s t p) ∅ :=
    fun n _ => hA n
  rw [he] at hmem
  simpa only [Submodule.mem_bot] using hmem

/-- The actual generic right-chart part of the original scalar-test
lemma: one free scalar functional per label separates the residual
kernel, with the original dimension and path-cap hypotheses. -/
theorem exists_actual_scalar_tests (s : G → ℕ) (t : H → ℕ)
    (hcap : ∀ g h, s g-t h≤3*t h+1)
    (hdim : finrank ℂ (Residual s t)≤Fintype.card (Nodes t)) :
    ∃ p : Param t → ℂ, eval p (regularPoly t)≠0 ∧
      ∃ ell : Nodes t → Module.Dual ℂ (G → ℂ),
        ∀ A : Residual s t, (∀ n,ell n (canonicalColumns s t p n A)=0) → A=0 := by
  classical
  obtain ⟨p,hp,hmin⟩ := exists_common_minimum s t
  let f (k : ℕ) : ℕ :=
    if h : ∃ S : Finset (Nodes t), S.card=k then
      finrank ℂ (SupportDimension.supported (canonicalColumns s t p) (Classical.choose h))
    else 0
  have hsym (S : Finset (Nodes t)) :
      finrank ℂ (SupportDimension.supported (canonicalColumns s t p) S)=f S.card := by
    have he : ∃ T : Finset (Nodes t), T.card=S.card := ⟨S,rfl⟩
    dsimp only [f]
    rw [dif_pos he]
    exact minimum_symmetry s t p hp hmin S (Classical.choose he)
      (Classical.choose_spec he).symm
  exact ⟨p,hp,DiagonalCompletion.symmetric_diagonal_completion
    (canonicalColumns s t p) f (minimum_injective s t hcap p hmin) hdim hsym⟩

end Actual

#print axioms exists_support_perm
#print axioms canonical_support_rank
#print axioms exists_common_minimum
#print axioms canonical_columns_permute
#print axioms canonical_support_permute
#print axioms minimum_symmetry
#print axioms regular_injective_witness
#print axioms minimum_injective
#print axioms exists_actual_scalar_tests
end ResearchVerification.Friedland.RectH2.ActualGenericCompletion
