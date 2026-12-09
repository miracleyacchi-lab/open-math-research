import ResearchVerification.Friedland.TensorBorderGlue

/-! Simultaneous scalar radial detection on finitely many actual
coordinate supports. Each support of cardinality at most r has a
coordinate-unit specialization. The product of nonzero determinant
polynomials gives the same r pairs for every support. -/

namespace ResearchVerification.Friedland.ScalarSupportDetector

open MvPolynomial
open scoped BigOperators

variable {J C R Q : Type}
  [Fintype J] [Fintype C] [Fintype R] [Fintype Q]

abbrev Param (J C R : Type) := R × (J ⊕ C)

noncomputable def matrix (e : Q ↪ J × C) :
    Matrix Q R (MvPolynomial (Param J C R) ℂ) :=
  fun q r => X (r,.inl (e q).1)*X (r,.inr (e q).2)

omit [Fintype J] [Fintype C] in
/-- The rectangular evaluation matrix is surjective at an actual
coordinate-unit specialization, whenever its row count fits. -/
theorem local_specialization (e : Q ↪ J × C)
    (hcard : Fintype.card Q ≤ Fintype.card R) :
    ∃ x : Param J C R → ℂ,
      Function.Surjective ((matrix e).map (eval x)).mulVec := by
  classical
  let eq := Fintype.equivFin Q
  let er := Fintype.equivFin R
  let iota : Q → R := fun q => er.symm ⟨(eq q).val,
    lt_of_lt_of_le (eq q).isLt hcard⟩
  have hi : Function.Injective iota := by
    intro q p h
    apply eq.injective
    apply Fin.ext
    have H := congrArg (fun i : Fin (Fintype.card R) => i.val) (er.symm.injective h)
    exact H
  let Y : R → J → ℂ := Function.extend iota
    (fun q j => if j=(e q).1 then 1 else 0) (fun _ _ => 0)
  let Z : R → C → ℂ := Function.extend iota
    (fun q k => if k=(e q).2 then 1 else 0) (fun _ _ => 0)
  let x : Param J C R → ℂ := fun (r,s) => s.elim (Y r) (Z r)
  have he (q p : Q) :
      eval x (matrix e q (iota p))=if q=p then 1 else 0 := by
    have hy (j : J) : Y (iota p) j=if j=(e p).1 then 1 else 0 := by
      simp only [Y,hi.extend_apply]
    have hz (k : C) : Z (iota p) k=if k=(e p).2 then 1 else 0 := by
      simp only [Z,hi.extend_apply]
    simp only [matrix,map_mul,eval_X,x,Sum.elim_inl,Sum.elim_inr,hy,hz]
    by_cases h : q=p
    · subst p
      simp
    · have hne : e q ≠ e p := fun hp => h (e.injective hp)
      by_cases hj : (e q).1=(e p).1
      · have hk : (e q).2 ≠ (e p).2 := fun hk => hne (Prod.ext hj hk)
        simp [h,hj,hk]
      · simp [h,hj]
  refine ⟨x,?_⟩
  intro T
  let v : R → ℂ := fun r => ∑ p : Q, if iota p=r then T p else 0
  refine ⟨v,?_⟩
  funext q
  change ((matrix e).map (eval x)).mulVec
    (fun r => ∑ p : Q, if iota p=r then T p else 0) q=T q
  rw [TensorBorderGlue.mulVec_column_extension]
  simp only [Matrix.map_apply,he,ite_mul,one_mul,zero_mul]
  simp

omit [Fintype J] [Fintype C] in
/-- Row surjectivity implies that the actual scalar radial equations
have zero kernel on the indicated support. -/
theorem zero_of_surjective (e : Q ↪ J × C) (x : Param J C R → ℂ)
    (hs : Function.Surjective ((matrix e).map (eval x)).mulVec)
    (f : Q → ℂ)
    (hf : ∀ r, (∑ q, f q*x (r,.inl (e q).1)*x (r,.inr (e q).2))=0) :
    f=0 := by
  classical
  let M := (matrix e).map (eval x)
  obtain ⟨A,hA⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hs
  have hL : A.transpose*M.transpose=1 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_one] using congrArg Matrix.transpose hA
  have hzero : M.transpose.mulVec f=0 := by
    funext r
    have H := hf r
    simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,M,Matrix.map_apply,
      matrix,map_mul,eval_X,Pi.zero_apply]
    calc
      _ = ∑ q, f q*x (r,.inl (e q).1)*x (r,.inr (e q).2) := by
        apply Finset.sum_congr rfl
        intro q _
        ring
      _ = 0 := H
  calc
    f=(1 : Matrix Q Q ℂ).mulVec f := by simp
    _=(A.transpose*M.transpose).mulVec f := by rw [hL]
    _=A.transpose.mulVec (M.transpose.mulVec f) := by rw [Matrix.mulVec_mulVec]
    _=0 := by rw [hzero]; simp

section Simultaneous

variable {K : Type} [Fintype K]

omit [Fintype J] [Fintype C] in
/-- All actual coordinate supports can be detected by a single tuple
of shared radial pairs, even with different support cardinalities. -/
theorem simultaneous (U : K → Type) [∀ k,Fintype (U k)]
    (e : ∀ k,U k ↪ J × C)
    (hcard : ∀ k,Fintype.card (U k) ≤ Fintype.card R) :
    ∃ Y : R → J → ℂ, ∃ Z : R → C → ℂ,
      ∀ (k : K) (f : U k → ℂ),
        (∀ r, (∑ q, f q*Y r (e k q).1*Z r (e k q).2)=0) → f=0 := by
  classical
  choose x hx using fun k => local_specialization (e k) (hcard k)
  choose P hP hgood using fun k => CommonBorderGlue.surjectivity_polynomial
    (matrix (e k)) (x k) (hx k)
  have hprod : (∏ k,P k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hP k
  have hex : ∃ x : Param J C R → ℂ, eval x (∏ k,P k) ≠ 0 := by
    by_contra! h
    apply hprod
    apply MvPolynomial.funext
    intro x
    rw [h x,map_zero]
  obtain ⟨x,hx⟩ := hex
  have hvals : (∏ k,eval x (P k)) ≠ 0 := by simpa only [map_prod] using hx
  refine ⟨fun r j => x (r,.inl j),fun r k => x (r,.inr k),?_⟩
  intro k f hf
  exact zero_of_surjective (e k) x
    (hgood k x (Finset.prod_ne_zero_iff.mp hvals k (Finset.mem_univ k))) f hf

end Simultaneous

#print axioms local_specialization
#print axioms simultaneous

end ResearchVerification.Friedland.ScalarSupportDetector
