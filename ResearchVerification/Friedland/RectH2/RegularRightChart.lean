import ResearchVerification.Friedland.RectH2.PolynomialRightChart
import ResearchVerification.Friedland.RectH2.RightChartPermutation

/-! Original 206ad431 §3.2 and 2c864453 §5.
A genuine common nonempty open of the right evaluation chart, stable
under every permutation of the shared labels. Invertibility and
distinct nonzero nodes are consequences of one nonzero polynomial.
This does not impose independent conditions on inverse entries. -/
namespace ResearchVerification.Friedland.RectH2.RegularRightChart

open Matrix WeightedMoments PolynomialRightChart MvPolynomial
open scoped BigOperators

variable {H : Type}

def permuteParams (t : H → ℕ) (p : Param t → ℂ)
    (σ : Equiv.Perm (Nodes t)) : Param t → ℂ :=
  Sum.elim (node t p ∘ σ) (fun q => weight t p (σ q.1) q.2)

theorem node_permute (t : H → ℕ) (p : Param t → ℂ)
    (σ : Equiv.Perm (Nodes t)) :
    node t (permuteParams t p σ) = node t p ∘ σ := rfl

theorem weight_permute (t : H → ℕ) (p : Param t → ℂ)
    (σ : Equiv.Perm (Nodes t)) :
    weight t (permuteParams t p σ) = weight t p ∘ σ := rfl

section Regularity
variable [Fintype H] [DecidableEq H]

noncomputable def nodeGood (t : H → ℕ) : R t :=
  ∏ n : Nodes t, MvPolynomial.X (.inl n) *
    (∏ k ∈ Finset.univ.erase n,
      (MvPolynomial.X (.inl n) - MvPolynomial.X (.inl k)))

/-- Exactly the node conditions in the original inverse chart. -/
theorem eval_nodeGood (t : H → ℕ) (p : Param t → ℂ) :
    eval p (nodeGood t) ≠ 0 ↔
      (∀ n, node t p n≠0) ∧ Function.Injective (node t p) := by
  classical
  unfold nodeGood
  simp only [map_prod,map_mul,map_sub,eval_X]
  change (∏ n : Nodes t, node t p n *
    (∏ k ∈ Finset.univ.erase n, (node t p n-node t p k))) ≠ 0 ↔ _
  constructor
  · intro h
    have hp (n : Nodes t) := (Finset.prod_ne_zero_iff.mp h) n (Finset.mem_univ n)
    refine ⟨fun n => (mul_ne_zero_iff.mp (hp n)).1,?_⟩
    intro n k he
    by_contra hne
    have hk : k ∈ Finset.univ.erase n :=
      Finset.mem_erase.mpr ⟨Ne.symm hne,Finset.mem_univ k⟩
    exact (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (hp n)).2)
      k hk (sub_eq_zero.mpr he)
  · rintro ⟨hn,hi⟩
    apply Finset.prod_ne_zero_iff.mpr
    intro n _
    apply mul_ne_zero (hn n)
    apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    apply sub_ne_zero.mpr
    intro he
    exact (Finset.mem_erase.mp hk).1 (hi he).symm

theorem nodeGood_nonzero (t : H → ℕ) : nodeGood t≠0 := by
  classical
  obtain ⟨x,hn,hcube,_⟩ := LagrangeRightChart.exists_global_nodes t
  let p : Param t → ℂ := Sum.elim x (fun _ => 0)
  have hi : Function.Injective x := fun _ _ h => hcube (congrArg (fun z : ℂ => z^3) h)
  have h : eval p (nodeGood t)≠0 := (eval_nodeGood t p).mpr ⟨hn,hi⟩
  intro hz
  apply h
  rw [hz,map_zero]

noncomputable def regularPoly (t : H → ℕ) : R t :=
  chartDet t * nodeGood t

theorem regularPoly_nonzero (t : H → ℕ) : regularPoly t≠0 :=
  mul_ne_zero (chartDet_nonzero t) (nodeGood_nonzero t)

/-- The polynomial open agrees exactly with the actual chart domain. -/
theorem regular_iff (t : H → ℕ) (p : Param t → ℂ) :
    eval p (regularPoly t)≠0 ↔
      (∀ n,node t p n≠0) ∧ Function.Injective (node t p) ∧
        (evaluation t 0 (node t p) (weight t p)).det≠0 := by
  classical
  unfold regularPoly
  rw [map_mul,mul_ne_zero_iff,eval_nodeGood]
  constructor
  · rintro ⟨hD,hn,hi⟩
    rw [eval_chartDet,eval_polyChart t p hn,Matrix.det_mul] at hD
    exact ⟨hn,hi,(mul_ne_zero_iff.mp hD).2⟩
  · rintro ⟨hn,hi,hE⟩
    refine ⟨?_,hn,hi⟩
    rw [eval_chartDet,eval_polyChart t p hn,Matrix.det_mul]
    apply mul_ne_zero _ hE
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun n _ => hn n)

/-- Use the actual inverse, with no arbitrary extension on the open. -/
noncomputable def canonicalInverse (t : H → ℕ) (p : Param t → ℂ) :
    Matrix (Nodes t) (Nodes t) ℂ :=
  (evaluation t 0 (node t p) (weight t p))⁻¹

theorem canonical_left_inverse (t : H → ℕ) (p : Param t → ℂ)
    (hp : eval p (regularPoly t)≠0) :
    canonicalInverse t p * evaluation t 0 (node t p) (weight t p)=1 := by
  have hD := ((regular_iff t p).mp hp).2.2
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hD)

theorem canonical_unique (t : H → ℕ) (p : Param t → ℂ)
    (hp : eval p (regularPoly t)≠0)
    (V : Matrix (Nodes t) (Nodes t) ℂ)
    (hV : V * evaluation t 0 (node t p) (weight t p)=1) :
    V=canonicalInverse t p := by
  let E := evaluation t 0 (node t p) (weight t p)
  have hE : E * canonicalInverse t p=1 :=
    Matrix.mul_nonsing_inv E (isUnit_iff_ne_zero.mpr ((regular_iff t p).mp hp).2.2)
  calc
    V = V*(E*canonicalInverse t p) := by rw [hE,Matrix.mul_one]
    _ = (V*E)*canonicalInverse t p := by rw [Matrix.mul_assoc]
    _ = canonicalInverse t p := by rw [show V*E=1 from hV,Matrix.one_mul]

/-- A row permutation is an actual parameter transformation. Its
canonical inverse is obtained by permuting the matching columns. -/
theorem regular_permute (t : H → ℕ) (p : Param t → ℂ)
    (hp : eval p (regularPoly t)≠0) (σ : Equiv.Perm (Nodes t)) :
    eval (permuteParams t p σ) (regularPoly t)≠0 := by
  obtain ⟨hn,hi,_⟩ := (regular_iff t p).mp hp
  apply (regular_iff t (permuteParams t p σ)).mpr
  rw [node_permute,weight_permute]
  refine ⟨fun n => hn (σ n),hi.comp σ.injective,?_⟩
  exact Matrix.det_ne_zero_of_left_inverse
    (RightChartPermutation.inverse_permute t (node t p) (weight t p)
      (canonicalInverse t p) (canonical_left_inverse t p hp) σ)

theorem canonical_inverse_permute (t : H → ℕ) (p : Param t → ℂ)
    (hp : eval p (regularPoly t)≠0) (σ : Equiv.Perm (Nodes t)) :
    canonicalInverse t (permuteParams t p σ) =
      (canonicalInverse t p).submatrix id σ := by
  symm
  apply canonical_unique t (permuteParams t p σ) (regular_permute t p hp σ)
  rw [node_permute,weight_permute]
  exact RightChartPermutation.inverse_permute t (node t p) (weight t p)
    (canonicalInverse t p) (canonical_left_inverse t p hp) σ

end Regularity

#print axioms node_permute
#print axioms weight_permute
#print axioms eval_nodeGood
#print axioms nodeGood_nonzero
#print axioms regularPoly_nonzero
#print axioms regular_iff
#print axioms canonical_left_inverse
#print axioms canonical_unique
#print axioms regular_permute
#print axioms canonical_inverse_permute
end ResearchVerification.Friedland.RectH2.RegularRightChart
