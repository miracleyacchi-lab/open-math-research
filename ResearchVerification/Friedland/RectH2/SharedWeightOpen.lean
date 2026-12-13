import ResearchVerification.Friedland.RectH2.ActualGenericCompletion

/-! Faithful to 206ad431 §3.2, after the actual right tuple is fixed:
the Hall–Rado scalar tests are represented by the original free left
weights at the shared labels. Their simultaneous injectivity is a
nonempty polynomial-open condition in those same weights, including
the unused extra-label weights. It can meet any proved nonzero left
chart polynomial without changing the already chosen right nodes.

The nonvanishing of the actual stacked left chart polynomial is
a separate obligation, not assumed to follow from this lemma. -/
namespace ResearchVerification.Friedland.RectH2.SharedWeightOpen

open Module Matrix MvPolynomial
open scoped BigOperators

theorem dual_as_sum {G : Type} [Fintype G]
    (ell : Module.Dual ℂ (G → ℂ)) (v : G → ℂ) :
    ell v = ∑ g : G, ell (Pi.basisFun ℂ G g) * v g := by
  classical
  calc
    ell v = ell (∑ g : G, v g • Pi.basisFun ℂ G g) := by
      congr 1
      simpa only [Pi.basisFun_repr] using ((Pi.basisFun ℂ G).sum_repr v).symm
    _ = _ := by
      simp only [map_sum,map_smul,smul_eq_mul,mul_comm]

section Weights

variable {I J G K E : Type} [Fintype I] [Fintype G] [Fintype K]
  [AddCommGroup E] [Module ℂ E]

abbrev Alpha (I J G : Type) := (I ⊕ J) × G

noncomputable def testLin (C₀ : I → E →ₗ[ℂ] (G → ℂ))
    (a : Alpha I J G → ℂ) : E →ₗ[ℂ] (I → ℂ) where
  toFun v i := ∑ g : G, a (Sum.inl i,g) * C₀ i v g
  map_add' v w := by
    funext i
    simp only [map_add,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c v := by
    funext i
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    simp only [RingHom.id_apply]
    ring

noncomputable def testMatrix (b : Basis K ℂ E)
    (C₀ : I → E →ₗ[ℂ] (G → ℂ)) :
    Matrix I K (MvPolynomial (Alpha I J G) ℂ) :=
  fun i j => ∑ g : G, MvPolynomial.X (Sum.inl i,g) *
    MvPolynomial.C (C₀ i (b j) g)

theorem eval_testMatrix [DecidableEq K] (b : Basis K ℂ E)
    (C₀ : I → E →ₗ[ℂ] (G → ℂ)) (a : Alpha I J G → ℂ) :
    (testMatrix (J:=J) b C₀).map (eval a) =
      LinearMap.toMatrix b (Pi.basisFun ℂ I) (testLin C₀ a) := by
  classical
  apply Matrix.ext
  intro i j
  rw [Matrix.map_apply,LinearMap.toMatrix_apply,Pi.basisFun_repr]
  change eval a (∑ g : G, MvPolynomial.X (Sum.inl i,g) *
    MvPolynomial.C (C₀ i (b j) g)) = ∑ g : G, a (Sum.inl i,g) * C₀ i (b j) g
  simp only [map_sum,map_mul,eval_X,eval_C]

section Rank
variable [FiniteDimensional ℂ E]

theorem full_rank_iff (b : Basis K ℂ E)
    (C₀ : I → E →ₗ[ℂ] (G → ℂ)) (a : Alpha I J G → ℂ) :
    finrank ℂ E ≤ ((testMatrix (J:=J) b C₀).map (eval a)).rank ↔
      ∀ v : E, (∀ i, (testLin C₀ a) v i=0) → v=0 := by
  classical
  rw [eval_testMatrix,Matrix.rank_eq_finrank_range_toLin _
    (Pi.basisFun ℂ I) b,Matrix.toLin_toMatrix]
  let F := testLin C₀ a
  constructor
  · intro h v hv
    have hR := F.finrank_range_add_finrank_ker
    change finrank ℂ E ≤ finrank ℂ (LinearMap.range F) at h
    have hz : finrank ℂ (LinearMap.ker F)=0 := by omega
    have he := Submodule.finrank_eq_zero.mp hz
    have hv' : v ∈ LinearMap.ker F := LinearMap.mem_ker.mpr (funext hv)
    rw [he] at hv'
    simpa only [Submodule.mem_bot] using hv'
  · intro h
    have hi : Function.Injective F := by
      intro u v he
      apply sub_eq_zero.mp
      apply h (u-v)
      intro i
      change F (u-v) i=0
      rw [map_sub,he,sub_self]; rfl
    exact le_of_eq (LinearMap.finrank_range_of_inj hi).symm

end Rank

omit [Fintype I] [Fintype K] in
/-- The scalar-test witness extends to the original independent
weight parameters of all left labels, including extra labels. -/
theorem exists_weight_witness (C₀ : I → E →ₗ[ℂ] (G → ℂ))
    (ell : I → Module.Dual ℂ (G → ℂ))
    (hell : ∀ v : E, (∀ i,ell i (C₀ i v)=0) → v=0) :
    ∃ a : Alpha I J G → ℂ,
      ∀ v : E, (∀ i,(testLin C₀ a) v i=0) → v=0 := by
  let a : Alpha I J G → ℂ := fun q =>
    q.1.elim (fun i => ell i (Pi.basisFun ℂ G q.2)) (fun _ => 0)
  refine ⟨a,?_⟩
  intro v hv
  apply hell v
  intro i
  rw [dual_as_sum]
  exact hv i

section Open
variable [FiniteDimensional ℂ E]

/-- Once the right tuple is fixed, the actual scalar tests and any
nonzero polynomial condition on the same left weights coexist. -/
theorem exists_weights_with_open (b : Basis K ℂ E)
    (C₀ : I → E →ₗ[ℂ] (G → ℂ))
    (ell : I → Module.Dual ℂ (G → ℂ))
    (hell : ∀ v : E, (∀ i,ell i (C₀ i v)=0) → v=0)
    (Q : MvPolynomial (Alpha I J G) ℂ) (hQ : Q≠0) :
    ∃ a : Alpha I J G → ℂ, eval a Q≠0 ∧
      ∀ v : E, (∀ i,(testLin C₀ a) v i=0) → v=0 := by
  classical
  obtain ⟨a₀,h₀⟩ := exists_weight_witness (J:=J) C₀ ell hell
  have hr := (full_rank_iff b C₀ a₀).mpr h₀
  obtain ⟨D,hD,hbound⟩ := GenericRankOpen.rank_bound_polynomial
    (testMatrix (J:=J) b C₀) a₀
  have he : ∃ a : Alpha I J G → ℂ, eval a (Q*D)≠0 := by
    by_contra! h
    apply mul_ne_zero hQ hD
    apply MvPolynomial.funext
    intro a
    rw [h a,map_zero]
  obtain ⟨a,ha⟩ := he
  rw [map_mul] at ha
  exact ⟨a,(mul_ne_zero_iff.mp ha).1,
    (full_rank_iff b C₀ a).mp (hr.trans (hbound a (mul_ne_zero_iff.mp ha).2))⟩

end Open
end Weights

section IndexedWeights

variable {I J N G K E : Type} [Fintype I] [Fintype G] [Fintype K]
  [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

/-- Transport the actual free left weights between the shared/extra
labeling and the evaluation-chart labeling. The scalar tests remain
on the very same weights; no independent copy of alpha is introduced. -/
theorem exists_indexed_weights_with_open
    (e : I ⊕ J ≃ N) (b : Basis K ℂ E)
    (C₀ : I → E →ₗ[ℂ] (G → ℂ)) (ell : I → Module.Dual ℂ (G → ℂ))
    (hell : ∀ v : E, (∀ i,ell i (C₀ i v)=0) → v=0)
    (Q : MvPolynomial (N × G) ℂ) (hQ : Q≠0) :
    ∃ a : Alpha I J G → ℂ,
      eval (fun q : N × G => a (e.symm q.1,q.2)) Q≠0 ∧
      ∀ v : E,(∀ i,testLin C₀ a v i=0) → v=0 := by
  classical
  let k : N × G → Alpha I J G := fun q => (e.symm q.1,q.2)
  have hk : Function.Injective k := by
    intro x y h
    apply Prod.ext
    · exact e.symm.injective (congrArg Prod.fst h)
    · exact congrArg (fun a : Alpha I J G => a.2) h
  have hR : MvPolynomial.rename k Q≠0 := by
    intro h
    apply hQ
    apply MvPolynomial.rename_injective _ hk
    rwa [map_zero]
  obtain ⟨a,ha,hsep⟩ := exists_weights_with_open b C₀ ell hell
    (MvPolynomial.rename k Q) hR
  refine ⟨a,?_,hsep⟩
  rw [MvPolynomial.eval_rename] at ha
  exact ha

end IndexedWeights

section Actual
open WeightedMoments PolynomialRightChart ActualSupportRank RegularRightChart
  ActualGenericCompletion
variable {G H J : Type} [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]

theorem exists_actual_weights_with_open (s : G → ℕ) (t : H → ℕ)
    (hcap : ∀ g h, s g-t h≤3*t h+1)
    (hdim : finrank ℂ (Residual s t)≤Fintype.card (Nodes t))
    (Q : (Param t → ℂ) → MvPolynomial (Alpha (Nodes t) J G) ℂ)
    (hQ : ∀ p, eval p (regularPoly t)≠0 → Q p≠0) :
    ∃ p : Param t → ℂ, eval p (regularPoly t)≠0 ∧
      ∃ a : Alpha (Nodes t) J G → ℂ, eval a (Q p)≠0 ∧
        ∀ v : Residual s t, (∀ i,testLin (canonicalColumns s t p) a v i=0) → v=0 := by
  obtain ⟨p,hp,ell,hell⟩ := exists_actual_scalar_tests s t hcap hdim
  obtain ⟨a,ha,hsep⟩ := exists_weights_with_open (residualBasis s t)
    (canonicalColumns s t p) ell hell (Q p) (hQ p hp)
  exact ⟨p,hp,a,ha,hsep⟩

end Actual

#print axioms dual_as_sum
#print axioms eval_testMatrix
#print axioms full_rank_iff
#print axioms exists_weight_witness
#print axioms exists_weights_with_open
#print axioms exists_indexed_weights_with_open
#print axioms exists_actual_weights_with_open
end ResearchVerification.Friedland.RectH2.SharedWeightOpen
