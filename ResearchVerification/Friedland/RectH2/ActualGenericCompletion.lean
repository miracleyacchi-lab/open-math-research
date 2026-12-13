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

section RepairedKernel
variable {I W E P J F : Type} [Fintype I] [Fintype J] [Fintype F]
  [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

/-- Original paper §5: the repair kernel varies with the right
parameters. Use polynomial rank maxima of the stacked repair and
masked detector on the fixed old space. The univ and empty masks
enforce respectively the repaired dimension cap and injectivity.
Permutation symmetry then gives genuine one-scalar-per-label tests
on the repaired kernel, not on the larger old kernel. -/
theorem exists_repaired_scalar_tests
    (K : (P → ℂ) → Submodule ℂ E)
    (C₀ : (P → ℂ) → I → E →ₗ[ℂ] (W → ℂ))
    (M : Finset I → Matrix F J (MvPolynomial P ℂ))
    (Q : MvPolynomial P ℂ) (hQ : Q≠0)
    (hidentity : ∀ x : P → ℂ,eval x Q≠0 → ∀ S : Finset I,
      ((M S).map (eval x)).rank+
        finrank ℂ ↥(K x ⊓ SupportDimension.supported (C₀ x) S)=finrank ℂ E)
    (hperm : ∀ x : P → ℂ,eval x Q≠0 → ∀ σ : Equiv.Perm I,
      ∃ y : P → ℂ,eval y Q≠0 ∧ K y=K x ∧ C₀ y=C₀ x ∘ σ)
    (hcap : ∃ x : P → ℂ,eval x Q≠0 ∧ finrank ℂ (K x)≤Fintype.card I)
    (hinj : ∃ x : P → ℂ,eval x Q≠0 ∧
      ∀ v : E,v ∈ K x → (∀ i,C₀ x i v=0) → v=0) :
    ∃ x : P → ℂ,eval x Q≠0 ∧
      ∃ ell : I → Module.Dual ℂ (W → ℂ),
        ∀ v : E,v ∈ K x → (∀ i,ell i (C₀ x i v)=0) → v=0 := by
  classical
  obtain ⟨x,hx,hmax⟩ := GenericRankOpen.simultaneous_maximal_ranks M Q hQ
  have hmin (y : P → ℂ) (hy : eval y Q≠0) (S : Finset I) :
      finrank ℂ ↥(K x ⊓ SupportDimension.supported (C₀ x) S)≤
        finrank ℂ ↥(K y ⊓ SupportDimension.supported (C₀ y) S) := by
    have h₁ := hidentity x hx S
    have h₂ := hidentity y hy S
    have h₃ := hmax S y
    omega
  let D : I → K x →ₗ[ℂ] (W → ℂ) := fun i => (C₀ x i).comp (K x).subtype
  have hD (S : Finset I) :
      finrank ℂ (SupportDimension.supported D S)=
        finrank ℂ ↥(K x ⊓ SupportDimension.supported (C₀ x) S) :=
    (SupportRankBridge.restrictedSupportEquiv (K x) (C₀ x) S).finrank_eq
  obtain ⟨y,hy,hdim⟩ := hcap
  have hdim' := hmin y hy (Finset.univ : Finset I)
  rw [SupportDimension.supported_univ,SupportDimension.supported_univ,
    inf_top_eq,inf_top_eq] at hdim'
  have hdimx : finrank ℂ (K x)≤Fintype.card I := hdim'.trans hdim
  obtain ⟨z,hz,hsep⟩ := hinj
  have hbot : K z ⊓ SupportDimension.supported (C₀ z) (∅ : Finset I)=⊥ := by
    apply le_antisymm _ bot_le
    intro v hv
    have hzero : v=0 := hsep v hv.1 (fun i => hv.2 i (by simp))
    rw [hzero]
    exact Submodule.zero_mem _
  have h0 := hmin z hz (∅ : Finset I)
  rw [hbot,finrank_bot] at h0
  have hD0 : SupportDimension.supported D ∅=⊥ := by
    apply Submodule.finrank_eq_zero.mp
    rw [hD]
    exact Nat.eq_zero_of_le_zero h0
  have hDin : ∀ v : K x,(∀ i,D i v=0) → v=0 := by
    intro v hv
    have hm : v ∈ SupportDimension.supported D ∅ := fun i _ => hv i
    rw [hD0] at hm
    simpa only [Submodule.mem_bot] using hm
  have hsym' (S T : Finset I) (hST : S.card=T.card) :
      finrank ℂ (SupportDimension.supported D S)=
        finrank ℂ (SupportDimension.supported D T) := by
    obtain ⟨σ,hσ⟩ := exists_support_perm S T hST
    obtain ⟨τ,hτ⟩ := exists_support_perm T S hST.symm
    obtain ⟨a,ha,hKa,hCa⟩ := hperm x hx σ
    obtain ⟨b,hb,hKb,hCb⟩ := hperm x hx τ
    have h₁ := hmin a ha S
    have h₂ := hmin b hb T
    rw [hKa,hCa,RightChartPermutation.supported_permute,hσ] at h₁
    rw [hKb,hCb,RightChartPermutation.supported_permute,hτ] at h₂
    rw [hD,hD]
    exact le_antisymm h₁ h₂
  let f (k : ℕ) : ℕ := if h : ∃ S : Finset I,S.card=k then
    finrank ℂ (SupportDimension.supported D (Classical.choose h)) else 0
  have hsym (S : Finset I) : finrank ℂ (SupportDimension.supported D S)=f S.card := by
    have he : ∃ T : Finset I,T.card=S.card := ⟨S,rfl⟩
    dsimp only [f]
    rw [dif_pos he]
    exact hsym' S (Classical.choose he) (Classical.choose_spec he).symm
  obtain ⟨ell,hell⟩ := DiagonalCompletion.symmetric_diagonal_completion
    D f hDin hdimx hsym
  refine ⟨x,hx,ell,?_⟩
  intro v hv h
  have hv' : (⟨v,hv⟩ : K x)=0 := hell ⟨v,hv⟩ h
  exact congrArg Subtype.val hv'

end RepairedKernel

section ActualPoleRepair
variable {G H W : Type} [Fintype G] [DecidableEq G]
  [Fintype H] [DecidableEq H] [Fintype W]

/-- The right moment on the actual canonical inverse, before clearing
denominators. The left multiplier stays fixed throughout the right
parameter selection. -/
noncomputable def actualPoleMoment (t : H → ℕ) (p : Param t → ℂ)
    (lam : ℂ) : Matrix (Output t) (Input t) ℂ :=
  projection t 0 (canonicalInverse t p) *
    diagonal (fun n => (node t p n-lam)⁻¹) *
      columns t 0 (node t p) (weight t p)

/-- Restrict the genuine pole repair to the old paired-path kernel.
The rows of L select precisely the desired left cokernel coordinates. -/
noncomputable def actualPoleRepair (s : G → ℕ) (t : H → ℕ)
    (L : Matrix W (Input s) ℂ) (lam : ℂ) (p : Param t → ℂ) :
    Residual s t →ₗ[ℂ] (W × Input t → ℂ) where
  toFun A q := (L*A.val*actualPoleMoment t p lam) q.1 q.2
  map_add' A B := by
    funext q
    change (L*(A.val+B.val)*actualPoleMoment t p lam) q.1 q.2 =
      (L*A.val*actualPoleMoment t p lam) q.1 q.2+
      (L*B.val*actualPoleMoment t p lam) q.1 q.2
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.add_apply]
  map_smul' c A := by
    funext q
    change (L*(c • A.val)*actualPoleMoment t p lam) q.1 q.2 =
      c*(L*A.val*actualPoleMoment t p lam) q.1 q.2
    simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul]

noncomputable def actualPoleRepairMatrix (s : G → ℕ) (t : H → ℕ)
    (L : Matrix W (Input s) ℂ) (lam : ℂ) :
    Matrix (W × Input t) (BasisIndex s t) (R t) :=
  fun q j => (L.map (C : ℂ →+* R t) *
    ((residualBasis s t j).val.map (C : ℂ →+* R t)) *
    poleNumerator t lam) q.1 q.2

/-- The polynomial repair matrix is exactly the actual repair on
the fixed old residual basis, multiplied by a common nonzero factor
on the regular pole-free domain. -/
theorem eval_actualPoleRepairMatrix (s : G → ℕ) (t : H → ℕ)
    (L : Matrix W (Input s) ℂ) (lam : ℂ) (p : Param t → ℂ)
    (hp : eval p (regularPolePoly t lam)≠0) :
    (actualPoleRepairMatrix s t L lam).map (eval p)=
      (eval p (chartDet t)*eval p (poleDen t lam)) •
        LinearMap.toMatrix (residualBasis s t) (Pi.basisFun ℂ (W × Input t))
          (actualPoleRepair s t L lam p) := by
  classical
  obtain ⟨hr,hl⟩ := (regularPole_iff t p lam).mp hp
  have hn := ((regular_iff t p).mp hr).1
  have hPole := eval_poleNumerator t p hn (canonicalInverse t p)
    (canonical_left_inverse t p hr) lam hl
  have hL : (L.map (C : ℂ →+* R t)).map (eval p)=L := by
    ext i j
    simp [Matrix.map_apply]
  ext q j
  rw [Matrix.smul_apply,smul_eq_mul,LinearMap.toMatrix_apply]
  simp only [Pi.basisFun_repr]
  let A := (residualBasis s t j).val
  have hA : (A.map (C : ℂ →+* R t)).map (eval p)=A := by
    ext i k
    simp [Matrix.map_apply]
  have he : (L.map (C : ℂ →+* R t) *
      A.map (C : ℂ →+* R t) * poleNumerator t lam).map (eval p)=
        (eval p (chartDet t)*eval p (poleDen t lam)) •
          (L*A*actualPoleMoment t p lam) := by
    rw [Matrix.map_mul,Matrix.map_mul,hL,hA,hPole,Matrix.mul_smul]
    rfl
  exact congrArg (fun M : Matrix W (Input t) ℂ => M q.1 q.2) he

noncomputable def repairedSupportMatrix (s : G → ℕ) (t : H → ℕ)
    (L : Matrix W (Input s) ℂ) (lam : ℂ) (S : Finset (Nodes t)) :
    Matrix ((W × Input t) ⊕ (Nodes t × G)) (BasisIndex s t) (R t) :=
  FiniteDeformation.stack (actualPoleRepairMatrix s t L lam) (supportMatrix s t S)

theorem actual_repaired_support_rank (s : G → ℕ) (t : H → ℕ)
    (L : Matrix W (Input s) ℂ) (lam : ℂ) (p : Param t → ℂ)
    (hp : eval p (regularPolePoly t lam)≠0) (S : Finset (Nodes t)) :
    ((repairedSupportMatrix s t L lam S).map (eval p)).rank+
      finrank ℂ ↥(LinearMap.ker (actualPoleRepair s t L lam p) ⊓
        SupportDimension.supported (canonicalColumns s t p) S)=
      finrank ℂ (Residual s t) := by
  classical
  obtain ⟨hr,hl⟩ := (regularPole_iff t p lam).mp hp
  have hn := ((regular_iff t p).mp hr).1
  have hd : eval p (chartDet t)≠0 := by
    change eval p (chartDet t*nodeGood t)≠0 at hr
    rw [map_mul] at hr
    exact (mul_ne_zero_iff.mp hr).1
  have hdp := eval_poleDen_ne_zero t p lam hl
  have hs : (repairedSupportMatrix s t L lam S).map (eval p)=
      FiniteDeformation.stack ((actualPoleRepairMatrix s t L lam).map (eval p))
        ((supportMatrix s t S).map (eval p)) := by
    ext q j
    cases q <;> rfl
  rw [hs]
  exact SupportRankBridge.cleared_combined_rank
    (residualBasis s t) (actualPoleRepair s t L lam p) (canonicalColumns s t p) S
    _ _ _ _ (mul_ne_zero hd hdp) hd
    (eval_actualPoleRepairMatrix s t L lam p hp)
    (eval_supportMatrix s t p hn (canonicalInverse t p)
      (canonical_left_inverse t p ((regularPole_iff t p lam).mp hp).1) S)

omit [Fintype W] in
theorem actualPoleRepair_permute (s : G → ℕ) (t : H → ℕ)
    (L : Matrix W (Input s) ℂ) (lam : ℂ) (p : Param t → ℂ)
    (hp : eval p (regularPoly t)≠0) (σ : Equiv.Perm (Nodes t)) :
    actualPoleRepair s t L lam (permuteParams t p σ)=
      actualPoleRepair s t L lam p := by
  apply LinearMap.ext
  intro A
  funext q
  change (L*A.val*actualPoleMoment t (permuteParams t p σ) lam) q.1 q.2 =
    (L*A.val*actualPoleMoment t p lam) q.1 q.2
  have he : actualPoleMoment t (permuteParams t p σ) lam=
      actualPoleMoment t p lam := pole_moment_permute t p hp σ lam
  rw [he]

end ActualPoleRepair

section PoleFreeDetector
variable {G H : Type} [Fintype G] [DecidableEq G]
  [Fintype H] [DecidableEq H]

/-- The original old-kernel detector has an injective witness even
after excluding an arbitrary fixed pole. This follows from the same
nonzero polynomial rank argument; no perturbation of chosen inverse
entries or extra diagonal tests is required. -/
theorem pole_free_injective_witness (s : G → ℕ) (t : H → ℕ)
    (lam : ℂ) (hcap : ∀ g h,s g-t h≤3*t h+1) :
    ∃ p : Param t → ℂ,eval p (regularPolePoly t lam)≠0 ∧
      ∀ A : Residual s t,(∀ n,canonicalColumns s t p n A=0) → A=0 := by
  classical
  obtain ⟨q,hq,hdet⟩ := regular_injective_witness s t hcap
  have hqrank := canonical_support_rank s t q hq ∅
  rw [SupportDimension.supported_empty _ hdet,finrank_bot,add_zero] at hqrank
  obtain ⟨p,hp,hmax⟩ := GenericRankOpen.simultaneous_maximal_ranks
    (supportMatrix s t) (regularPolePoly t lam) (regularPolePoly_nonzero t lam)
  have hprank := canonical_support_rank s t p ((regularPole_iff t p lam).mp hp).1 ∅
  have hbound := hmax (∅ : Finset (Nodes t)) q
  rw [hqrank] at hbound
  have hz : finrank ℂ (SupportDimension.supported (canonicalColumns s t p) ∅)=0 :=
    by omega
  have he := Submodule.finrank_eq_zero.mp hz
  refine ⟨p,hp,?_⟩
  intro A hA
  have hm : A ∈ SupportDimension.supported (canonicalColumns s t p) ∅ :=
    fun n _ => hA n
  rw [he] at hm
  simpa only [Submodule.mem_bot] using hm

end PoleFreeDetector

section PoleScalarTests
variable {G H W : Type} [Fintype G] [DecidableEq G]
  [Fintype H] [DecidableEq H] [Fintype W]

/-- The right-hand Hall--Rado step for the genuine fixed-left
one-pole repair. Only the actual rank/dimension witness remains
as a premise; polynomial rank identities, label symmetry and the
detector witness have all been instantiated with the original chart. -/
theorem exists_actual_pole_scalar_tests (s : G → ℕ) (t : H → ℕ)
    (L : Matrix W (Input s) ℂ) (lam : ℂ)
    (hpath : ∀ g h,s g-t h≤3*t h+1)
    (hdim : ∃ p : Param t → ℂ,eval p (regularPolePoly t lam)≠0 ∧
      finrank ℂ (LinearMap.ker (actualPoleRepair s t L lam p))≤
        Fintype.card (Nodes t)) :
    ∃ p : Param t → ℂ,eval p (regularPolePoly t lam)≠0 ∧
      ∃ ell : Nodes t → Module.Dual ℂ (G → ℂ),
        ∀ A : Residual s t,actualPoleRepair s t L lam p A=0 →
          (∀ n,ell n (canonicalColumns s t p n A)=0) → A=0 := by
  classical
  obtain ⟨q,hq,hdet⟩ := pole_free_injective_witness s t lam hpath
  obtain ⟨p,hp,ell,hell⟩ := exists_repaired_scalar_tests
    (fun p => LinearMap.ker (actualPoleRepair s t L lam p))
    (canonicalColumns s t) (repairedSupportMatrix s t L lam)
    (regularPolePoly t lam) (regularPolePoly_nonzero t lam)
    (fun p hp S => actual_repaired_support_rank s t L lam p hp S)
    (by
      intro p hp σ
      have hr := ((regularPole_iff t p lam).mp hp).1
      refine ⟨permuteParams t p σ,regularPole_permute t p lam hp σ,?_,?_⟩
      · rw [actualPoleRepair_permute s t L lam p hr σ]
      · exact canonical_columns_permute s t p hr σ)
    hdim ⟨q,hq,fun A _ => hdet A⟩
  exact ⟨p,hp,ell,fun A hA => hell A (LinearMap.mem_ker.mpr hA)⟩

end PoleScalarTests

#print axioms eval_actualPoleRepairMatrix
#print axioms actual_repaired_support_rank
#print axioms actualPoleRepair_permute
#print axioms pole_free_injective_witness
#print axioms exists_actual_pole_scalar_tests
#print axioms exists_repaired_scalar_tests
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
