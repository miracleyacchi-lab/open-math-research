import ResearchVerification.Friedland.RectH2.LeftRankOpen
import Mathlib.Data.Set.Finite.Range

/-! Original 206ad431 §3.1–3.2: choose the actual right tuple,
extend its nodes to all left labels, and then choose the very same
left weights for both the full stacked rank and the scalar detector.
The diagonal condition is the literal diagonal of A_L X B_R^T.
This is the joint chart construction, not yet the finite tangent lift. -/
namespace ResearchVerification.Friedland.RectH2.JointEvaluationChart

open Matrix Module WeightedMoments PolynomialRightChart
  ActualSupportRank RegularRightChart ActualGenericCompletion
  SharedWeightOpen LeftRankOpen MvPolynomial
open scoped BigOperators

/-- Extend a finite family of distinct nonzero complex nodes without
moving any of its existing entries. -/
theorem extend_nodes {I J : Type} [Fintype I] [Fintype J]
    (x : I → ℂ) (hx : Function.Injective x) (hn : ∀ i,x i≠0) :
    ∃ z : I ⊕ J → ℂ, Function.Injective z ∧
      (∀ i,z i≠0) ∧ (∀ i,z (.inl i)=x i) := by
  classical
  let S : Set ℂ := {0} ∪ Set.range x
  have hS : S.Finite := (Set.finite_singleton 0).union (Set.finite_range x)
  let emb := hS.infinite_compl.natEmbedding Sᶜ
  let k : J → ↥(Sᶜ : Set ℂ) := fun j => emb (Fintype.equivFin J j).val
  have hk : Function.Injective k := by
    intro i j he
    apply (Fintype.equivFin J).injective
    exact Fin.ext (emb.injective he)
  let z : I ⊕ J → ℂ := Sum.elim x (fun j => (k j).val)
  have hf (j : J) : (k j).val ∉ S := (k j).property
  have hcross (i : I) (j : J) : x i ≠ (k j).val := by
    intro h
    apply hf j
    rw [← h]
    exact Or.inr ⟨i,rfl⟩
  refine ⟨z,?_,?_,fun _ => rfl⟩
  · intro a b hab
    cases a with
    | inl i =>
      cases b with
      | inl j => exact congrArg Sum.inl (hx hab)
      | inr j => exact (hcross i j hab).elim
    | inr i =>
      cases b with
      | inl j => exact (hcross j i hab.symm).elim
      | inr j => exact congrArg Sum.inr (hk (Subtype.ext hab))
  · intro i
    cases i with
    | inl i => exact hn i
    | inr j =>
      intro h
      apply hf j
      change (k j).val=0 at h
      exact Or.inl h

section Chart
variable {G H J : Type} [Fintype G] [DecidableEq G]
  [Fintype H] [DecidableEq H]

/-- The actual shared diagonal agrees with the chosen alpha-row
test. In particular the diagonal is not a free extra equation. -/
theorem shared_diagonal (s : G → ℕ) (t : H → ℕ)
    (p : Param t → ℂ) (z : Nodes t ⊕ J → ℂ)
    (hz : ∀ i,z (.inl i)=node t p i)
    (hn : ∀ i,node t p i≠0)
    (a : Alpha (Nodes t) J G → ℂ) (X : Residual s t) (i : Nodes t) :
    (columns s 1 z (fun n g => a (n,g)) * X.val *
      projection t 0 (canonicalInverse t p)) (.inl i) i =
      testLin (canonicalColumns s t p) a X i := by
  classical
  rw [Matrix.mul_assoc,Matrix.mul_apply,Fintype.sum_sigma]
  change (∑ g : G, ∑ j : Fin (s g),
    (a (Sum.inl i,g) * (z (.inl i))⁻¹ *
        (z (.inl i))^(3*j.val+1)) *
      (X.val * projection t 0 (canonicalInverse t p)) ⟨g,j⟩ i) =
    ∑ g : G, a (Sum.inl i,g) *
      (∑ j : Fin (s g), (node t p i)^(3*j.val) *
        (X.val * projection t 0 (canonicalInverse t p)) ⟨g,j⟩ i)
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hz i,pow_succ]
  have H : (node t p i)⁻¹*node t p i=1 := inv_mul_cancel₀ (hn i)
  calc
    _ = ((node t p i)⁻¹*node t p i) *
        (a (Sum.inl i,g) * (node t p i)^(3*j.val) *
          (X.val * projection t 0 (canonicalInverse t p)) ⟨g,j⟩ i) := by ring
    _ = _ := by rw [H,one_mul,mul_assoc]

/-- Choose the common actual chart with the literal diagonal detector
and the exact left and right kernel bases. The only size hypotheses
are the original path cap, dimension cap and left label equivalence. -/
theorem exists_joint_chart [Fintype J] (s : G → ℕ) (t : H → ℕ)
    (e : Nodes t ⊕ J ≃ Index s 1)
    (hcap : ∀ g h, s g-t h≤3*t h+1)
    (hdim : finrank ℂ (Residual s t)≤Fintype.card (Nodes t)) :
    ∃ p : Param t → ℂ, eval p (regularPoly t)≠0 ∧
      ∃ z : Nodes t ⊕ J → ℂ, Function.Injective z ∧
        (∀ i,z i≠0) ∧ (∀ i,z (.inl i)=node t p i) ∧
      ∃ a : Alpha (Nodes t) J G → ℂ,
      ∃ V : Matrix (Index s 1) (Index s 1) ℂ,
        V*evaluation s 1 (z ∘ e.symm) (leftAlpha s e a)=1 ∧
        (LeftStackedRank.leftStack s (z ∘ e.symm) V).rank =
          2*Fintype.card (Output s) ∧
        LinearMap.ker (LeftStackedRank.leftStack s (z ∘ e.symm) V).mulVecLin =
          LinearMap.range (columns s 1 (z ∘ e.symm) (leftAlpha s e a)).mulVecLin ∧
        LinearMap.ker (RightStackedRank.rightStack t (node t p) (weight t p)).mulVecLin =
          LinearMap.range (projection t 0 (canonicalInverse t p)).transpose.mulVecLin ∧
        (∀ X : Residual s t,
          (∀ i : Nodes t, (columns s 1 z (fun n g => a (n,g)) * X.val *
            projection t 0 (canonicalInverse t p)) (.inl i) i=0) → X=0) := by
  classical
  obtain ⟨p,hp,ell,hell⟩ := exists_actual_scalar_tests s t hcap hdim
  obtain ⟨hn,hi,_⟩ := (regular_iff t p).mp hp
  obtain ⟨z,hzi,hzn,hze⟩ := extend_nodes (J:=J) (node t p) hi hn
  obtain ⟨Q,hQ,hleft⟩ := exists_left_rank_open s e z hzi hzn
  obtain ⟨a,ha,hsep⟩ := exists_weights_with_open (residualBasis s t)
    (canonicalColumns s t p) ell hell Q hQ
  obtain ⟨V,hV,hr⟩ := hleft a ha
  refine ⟨p,hp,z,hzi,hzn,hze,a,V,hV,hr,?_,?_,?_⟩
  · exact exact_generic_left_kernel s (z ∘ e.symm) (leftAlpha s e a) V hV hr
  · exact RightStackedRank.exact_right_kernel t (node t p) (weight t p)
      (canonicalInverse t p) (Equiv.refl (Nodes t)) (canonical_left_inverse t p hp)
  · intro X hX
    apply hsep X
    intro i
    rw [← shared_diagonal s t p z hze hn a X i]
    exact hX i

end Chart

#print axioms extend_nodes
#print axioms shared_diagonal
#print axioms exists_joint_chart
end ResearchVerification.Friedland.RectH2.JointEvaluationChart
