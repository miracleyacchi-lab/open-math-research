import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- Algebraic form of the first-order rational-chart dominance step.
   No inverse function theorem, no analytic approximation, no new axioms.
   This is a source candidate until strict verification. -/
namespace RectangularH3.FBOriginalV24
open scoped BigOperators
open MvPolynomial

variable {I K : Type*} [Field K] [Infinite K]

private def exponentWeight (m : I →₀ Nat) : Nat := m.sum (fun _ e => e)

omit [Infinite K] in
private theorem prod_scaled (m : I →₀ Nat) (u : I → K) (t : K) :
    m.prod (fun i e => (t*u i)^e) = t^(exponentWeight m) * m.prod (fun i e => u i^e) := by
  classical
  unfold exponentWeight Finsupp.prod Finsupp.sum
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

omit [Infinite K] in
private theorem eval_monomial_sum (p : MvPolynomial I K) (u : I→K) :
    MvPolynomial.eval u p = ∑ m ∈ p.support, p.coeff m * m.prod (fun i e => u i^e) := by
  classical
  calc
    MvPolynomial.eval u p = MvPolynomial.eval u (∑ m ∈ p.support, monomial m (p.coeff m)) := congrArg (MvPolynomial.eval u) p.as_sum
    _ = _ := by simp only [map_sum,MvPolynomial.eval_monomial]

/-- One rational first-order curve through a point, for each prescribed slope,
    suffices for Zariski density. `num` is the coefficient after factoring out
    t; `den.eval 0≠0` is the actual chart's nonvanishing denominator. The
    membership condition concerns actual points only; polynomial directions
    themselves are not admitted as actual points. -/
theorem rational_curves_dense (S : Set (I→K)) (b : I→K)
    (curves : ∀ s : I→K, ∃ (den : Polynomial K) (num : I→Polynomial K),
      den.eval 0 ≠ 0 ∧ (∀ i, (num i).eval 0 = den.eval 0 * s i) ∧
      (∀ t : K, den.eval t ≠ 0 → (fun i => b i + t*(num i).eval t / den.eval t) ∈ S))
    (q : MvPolynomial I K) (hq : q≠0) :
    ∃ x ∈ S, MvPolynomial.eval x q ≠0 := by
  classical
  let p : MvPolynomial I K := MvPolynomial.aeval (fun i : I => X i + C (b i)) q
  have tr (u : I→K) : MvPolynomial.eval u p = MvPolynomial.eval (fun i => b i+u i) q := by
    -- Composition of the evaluation algebra morphisms gives translation.
    change MvPolynomial.eval u (MvPolynomial.aeval (fun i : I => X i+C (b i)) q) = _
    rw [← MvPolynomial.aeval_eq_eval, ← MvPolynomial.aeval_eq_eval]
    rw [MvPolynomial.comp_aeval_apply]
    congr 1
    ext i
    simp [add_comm]
  have hp : p≠0 := by
    intro e
    apply hq
    apply MvPolynomial.funext
    intro x
    have h := tr (fun i => x i-b i)
    rw [e] at h
    simpa using h.symm
  have hs : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  let E := p.support.image exponentWeight
  have hE : E.Nonempty := hs.image _
  let lo := E.min' hE
  let hi := E.max' hE
  have hweights (m : I→₀ Nat) (hm : m∈p.support) : lo≤exponentWeight m ∧ exponentWeight m≤hi := by
    have mem : exponentWeight m ∈ E := Finset.mem_image.mpr ⟨m,hm,rfl⟩
    exact ⟨Finset.min'_le _ _ mem, Finset.le_max' _ _ mem⟩
  have loMem : lo∈E := Finset.min'_mem _ _
  obtain ⟨m0,hm0,hm0w⟩ := Finset.mem_image.mp loMem
  let lead : MvPolynomial I K := ∑ m ∈ p.support with exponentWeight m=lo, monomial m (p.coeff m)
  have lead_ne : lead≠0 := by
    intro e
    have h := congrArg (MvPolynomial.coeff m0) e
    have h0 : m0∈p.support.filter (fun m => exponentWeight m=lo) := Finset.mem_filter.mpr ⟨hm0,hm0w⟩
    rw [show lead = ∑ m ∈ p.support.filter (fun m => exponentWeight m=lo), monomial m (p.coeff m) from rfl] at h
    simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,MvPolynomial.coeff_zero] at h
    rw [Finset.sum_eq_single m0] at h
    · exact (MvPolynomial.mem_support_iff.mp hm0) (by simpa using h)
    · intro m _ ne
      simp [ne]
    · exact fun hn => (hn h0).elim
  obtain ⟨s,hslope⟩ : ∃ s : I→K, MvPolynomial.eval s lead≠0 := by
    by_contra! h
    apply lead_ne
    apply MvPolynomial.funext
    intro x
    simpa using h x
  obtain ⟨den,num,hden,hnum,hactual⟩ := curves s
  have hiden : lo≤hi := by
    rw [←hm0w]
    exact (hweights m0 hm0).2
  let term (m : I→₀ Nat) : Polynomial K :=
    Polynomial.C (p.coeff m) * Polynomial.X^(exponentWeight m-lo) * den^(hi-exponentWeight m) *
    m.prod (fun i e => (num i)^e)
  let R : Polynomial K := ∑ m ∈ p.support, term m
  have evalterm (m : I→₀ Nat) (t : K) :
      (term m).eval t = p.coeff m * t^(exponentWeight m-lo) * (den.eval t)^(hi-exponentWeight m) *
        m.prod (fun i e => ((num i).eval t)^e) := by
    unfold term Finsupp.prod
    simp [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_prod]
  have evallead : MvPolynomial.eval s lead =
      ∑ m ∈ p.support.filter (fun m => exponentWeight m=lo), p.coeff m * m.prod (fun i e => s i^e) := by
    simp [lead,MvPolynomial.eval_monomial]
  have term0 (m : I→₀ Nat) (hm : m∈p.support) : (term m).eval 0 =
      if exponentWeight m=lo then (den.eval 0)^hi * (p.coeff m * m.prod (fun i e => s i^e)) else 0 := by
    have hw := hweights m hm
    rw [evalterm]
    by_cases he : exponentWeight m=lo
    · rw [if_pos he]
      simp only [hnum,prod_scaled,he,Nat.sub_self,pow_zero,mul_one]
      have hh : (den.eval 0)^(hi-lo) * (den.eval 0)^lo = (den.eval 0)^hi := by
        rw [←pow_add,Nat.sub_add_cancel hiden]
      calc
        _ = (den.eval 0)^(hi-lo) * (den.eval 0)^lo * (p.coeff m * m.prod (fun i e => s i^e)) := by ring
        _ = _ := by rw [hh]
    · rw [if_neg he]
      have hpos : 0<exponentWeight m-lo := by omega
      rw [zero_pow (Nat.ne_of_gt hpos)]
      ring
  have evalR0 : R.eval 0=(den.eval 0)^hi * MvPolynomial.eval s lead := by
    unfold R
    rw [Polynomial.eval_finsetSum,evallead,Finset.mul_sum,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m hm
    rw [term0 m hm]
  have hR : R≠0 := by
    intro e
    rw [e,Polynomial.eval_zero] at evalR0
    exact (mul_ne_zero (pow_ne_zero _ hden) hslope) evalR0.symm
  have hden' : den≠0 := fun e => hden (by simp [e])
  let P := Polynomial.X*den*R
  have hP : P≠0 := mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero hden') hR
  obtain ⟨t,ht⟩ : ∃ t : K, P.eval t≠0 := by
    by_contra! h
    apply hP
    apply Polynomial.eq_zero_of_infinite_isRoot
    simpa [Polynomial.IsRoot,h] using (Set.infinite_univ : (Set.univ : Set K).Infinite)
  have htne : t≠0 := by intro e; apply ht; simp [P,e]
  have hdt : den.eval t≠0 := by intro e; apply ht; simp [P,e]
  have hRt : R.eval t≠0 := by intro e; apply ht; simp [P,e]
  let x : I→K := fun i => b i + t*(num i).eval t / den.eval t
  refine ⟨x,hactual t hdt,?_⟩
  have scaled (m : I→₀ Nat) (hm : m∈p.support) :
      (den.eval t)^hi * (p.coeff m * m.prod (fun i e => (t*(num i).eval t/den.eval t)^e)) = t^lo * (term m).eval t := by
    have hw := hweights m hm
    have ef : (fun i : I => t*(num i).eval t/den.eval t) = fun i => (t/den.eval t)*(num i).eval t := by
      funext i
      ring
    have ep : m.prod (fun i e => (t*(num i).eval t/den.eval t)^e) =
        (t/den.eval t)^(exponentWeight m)*m.prod (fun i e => ((num i).eval t)^e) := by
      calc
        _ = m.prod (fun i e => ((t/den.eval t)*(num i).eval t)^e) := by
          congr 1
          funext i e
          rw [congrFun ef i]
        _ = _ := prod_scaled m (fun i => (num i).eval t) (t/den.eval t)
    rw [ep,evalterm,div_pow]
    have htPow : t^lo*t^(exponentWeight m-lo)=t^(exponentWeight m) := by rw [←pow_add,Nat.add_sub_of_le hw.1]
    have hdPow : (den.eval t)^(hi-exponentWeight m)*(den.eval t)^(exponentWeight m)=(den.eval t)^hi := by rw [←pow_add,Nat.sub_add_cancel hw.2]
    rw [←hdPow,←htPow]
    field_simp [pow_ne_zero _ hdt]
  have final : (den.eval t)^hi * MvPolynomial.eval (fun i => t*(num i).eval t/den.eval t) p = t^lo * R.eval t := by
    rw [eval_monomial_sum]
    unfold R
    rw [Polynomial.eval_finsetSum,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    exact scaled
  intro hqzero
  have e0 := tr (fun i => t*(num i).eval t/den.eval t)
  change MvPolynomial.eval (fun i => t*(num i).eval t/den.eval t) p = MvPolynomial.eval x q at e0
  rw [e0,hqzero,mul_zero] at final
  exact (mul_ne_zero (pow_ne_zero _ htne) hRt) final.symm

#print axioms rational_curves_dense
end RectangularH3.FBOriginalV24
