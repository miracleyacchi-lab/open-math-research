import ResearchVerification.Friedland.ScalarRadialIncidence
import ResearchVerification.Friedland.SquareH2.ProjectiveLinearRadial

/-! Finite normalized polynomial matrix covers. One actual nonzero
coordinate of each affine parametrization is fixed to 1; the
remaining parameter count is exactly one smaller. This interface
also applies to determinant-cleared Schur charts, whose outputs
may be nonzero scalar multiples of the original matrix rather than
literally the matrix itself. No independent inverse entries or
assumed genericity of the matrix coefficients are used. -/

namespace ResearchVerification.Friedland.SquareH2.NormalizedChartExclusion

open MvPolynomial
open scoped BigOperators

variable {P I J R : Type}

noncomputable def normalized (F : I → J → MvPolynomial P ℂ) (q : P)
    (i : I) (j : J) : MvPolynomial (ProjectiveLinearRadial.Param q) ℂ :=
  (MvPolynomial.aeval (ProjectiveLinearRadial.coord q)) (F i j)

/-- Specialize a coordinate to 1, leaving the actual values of
every other coordinate unchanged. -/
theorem coord_at_one (x : P → ℂ) (q : P) (hq : x q=1) (a : P) :
    eval (fun t : ProjectiveLinearRadial.Param q => x t.val)
      (ProjectiveLinearRadial.coord q a)=x a := by
  classical
  by_cases h : a=q
  · subst a
    simp [ProjectiveLinearRadial.coord,hq]
  · simp [ProjectiveLinearRadial.coord,h]

theorem normalized_eval (F : I → J → MvPolynomial P ℂ) (q : P)
    (x : P → ℂ) (hq : x q=1) (i : I) (j : J) :
    eval (fun t : ProjectiveLinearRadial.Param q => x t.val)
      (normalized F q i j)=eval x (F i j) := by
  have H :
      (MvPolynomial.aeval (fun t : ProjectiveLinearRadial.Param q => x t.val)).comp
        (MvPolynomial.aeval (ProjectiveLinearRadial.coord q))=
      MvPolynomial.aeval x := by
    ext a
    simp only [AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_eq_eval]
    exact coord_at_one x q hq a
  simpa only [normalized,AlgHom.comp_apply,MvPolynomial.aeval_eq_eval] using
    DFunLike.congr_fun H (F i j)

/-- A uniform nonzero exclusion polynomial for any finite family
of matrix charts of affine dimension at most E, provided the
actual nonzero matrix has a representation up to nonzero scale
with at least one parameter equal to 1. In particular E equal
to the affine bound is allowed. -/
theorem exclusion {K : Type} [Fintype K] [Fintype I] [Fintype J] [Fintype R]
    (P : K → Type) [∀ k,Fintype (P k)]
    (F : ∀ k,I → J → MvPolynomial (P k) ℂ)
    (S : Set (Matrix I J ℂ)) (hI : Nonempty I)
    (hbudget : ∀ k,Fintype.card (P k) ≤ Fintype.card R)
    (hcover : ∀ M ∈ S,M ≠ 0 →
      ∃ (k : K) (x : P k → ℂ) (q : P k) (c : ℂ),
        x q=1 ∧ c ≠ 0 ∧ ∀ i j,eval x (F k i j)=c*M i j) :
    ∃ Q : MvPolynomial (R × (I ⊕ J)) ℂ,Q ≠ 0 ∧
      ∀ v : R × (I ⊕ J) → ℂ,eval v Q ≠ 0 →
        ∀ M ∈ S,
          (∀ r,(∑ i,∑ j,M i j*v (r,.inl i)*v (r,.inr j))=0) →
          M=0 := by
  classical
  let T := Σ k : K,P k
  have hb (a : T) : Fintype.card (ProjectiveLinearRadial.Param a.2) <
      Fintype.card R := by
    rw [ProjectiveLinearRadial.param_card]
    have hp : 0 < Fintype.card (P a.1) :=
      Fintype.card_pos_iff.mpr ⟨a.2⟩
    have h := hbudget a.1
    omega
  choose Q hQ hzero using fun a : T =>
    ScalarRadialIncidence.radial_relation (R:=R) (normalized (F a.1) a.2) hI (hb a)
  refine ⟨∏ a,Q a,Finset.prod_ne_zero_iff.mpr (fun a _ => hQ a),?_⟩
  intro v hv M hM hr
  rw [map_prod] at hv
  by_contra hn
  obtain ⟨k,x,q,c,hq,hc,hrep⟩ := hcover M hM hn
  let a : T := ⟨k,q⟩
  let u : ProjectiveLinearRadial.Param a.2 → ℂ := fun t => x t.val
  have he (i : I) (j : J) : eval u (normalized (F a.1) a.2 i j)=c*M i j :=
    (normalized_eval (F k) q x hq i j).trans (hrep i j)
  have hentry : ∃ i j,M i j ≠ 0 := by
    by_contra! H
    apply hn
    ext i j
    exact H i j
  obtain ⟨i,j,hij⟩ := hentry
  have hnon : ∃ i j,eval u (normalized (F a.1) a.2 i j) ≠ 0 :=
    ⟨i,j,by rw [he]; exact mul_ne_zero hc hij⟩
  have hrad (r : R) : (∑ i,∑ j,eval u (normalized (F a.1) a.2 i j)*
      v (r,.inl i)*v (r,.inr j))=0 := by
    simp_rw [he]
    calc
      _ = c*(∑ i,∑ j,M i j*v (r,.inl i)*v (r,.inr j)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = 0 := by rw [hr r,mul_zero]
  exact (Finset.prod_ne_zero_iff.mp hv a (Finset.mem_univ a))
    (hzero a u v hnon hrad)

/-- A convenient way to obtain a normalized witness for a
polynomial chart: some coordinates scale by c, the others are
basis coefficients left fixed, and the whole chart scales by a
positive power of c. No assumption of ordinary total homogeneity. -/
def rescale (w : P → Bool) (c : ℂ) (x : P → ℂ) : P → ℂ :=
  fun a => if w a then c*x a else x a

theorem normalize_weighted (F : I → J → MvPolynomial P ℂ)
    (w : P → Bool) (d : ℕ) (hd : 0<d)
    (hs : ∀ (c : ℂ) (x : P → ℂ) i j,
      eval (rescale w c x) (F i j)=c^d*eval x (F i j))
    (x : P → ℂ) (h : ∃ i j,eval x (F i j) ≠ 0) :
    ∃ (q : P) (u : P → ℂ) (c : ℂ),u q=1 ∧ c ≠ 0 ∧
      ∀ i j,eval u (F i j)=c*eval x (F i j) := by
  classical
  have hex : ∃ q,w q=true ∧ x q ≠ 0 := by
    by_contra! H
    have he : rescale w 0 x=x := by
      funext a
      cases hw : w a
      · simp [rescale,hw]
      · simp [rescale,hw,H a hw]
    obtain ⟨i,j,hij⟩ := h
    have hh := hs 0 x i j
    rw [he,zero_pow (Nat.ne_of_gt hd),zero_mul] at hh
    exact hij hh
  obtain ⟨q,hq,hx⟩ := hex
  refine ⟨q,rescale w (x q)⁻¹ x,(x q)⁻¹ ^ d,?_,
    pow_ne_zero _ (inv_ne_zero hx),?_⟩
  · simp [rescale,hq,hx]
  · exact hs (x q)⁻¹ x

#print axioms normalized_eval
#print axioms exclusion
#print axioms normalize_weighted

end ResearchVerification.Friedland.SquareH2.NormalizedChartExclusion
