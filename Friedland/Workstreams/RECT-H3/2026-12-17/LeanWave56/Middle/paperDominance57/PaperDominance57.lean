import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Lowest-degree separation for realized record charts. Each input
arc must consist of actual records, wherever its denominator is nonzero. -/
namespace RectangularH3.PaperDominance57
open MvPolynomial
open scoped BigOperators Polynomial
variable {K σ : Type*} [Field K]

noncomputable def centered (p : MvPolynomial σ K) (b : σ → K) :=
  bind₁ (fun i => X i + C (b i)) p

theorem eval_centered (p : MvPolynomial σ K) (b v : σ → K) :
    eval v (centered p b) = eval (fun i => v i + b i) p := by
  change eval₂Hom (RingHom.id K) v (bind₁ (fun i => X i + C (b i)) p) =
    eval₂Hom (RingHom.id K) (fun i => v i + b i) p
  rw [eval₂Hom_bind₁]
  have h : (fun i => eval₂Hom (RingHom.id K) v (X i + C (b i))) =
      (fun i => v i + b i) := by
    funext i
    simp only [map_add,eval₂Hom_X',eval₂Hom_C,RingHom.id_apply]
  rw [h]

theorem centered_ne_zero [Infinite K] {p : MvPolynomial σ K} (hp : p ≠ 0) (b : σ → K) :
    centered p b ≠ 0 := by
  intro h
  apply hp
  apply MvPolynomial.funext
  intro v
  simpa [h] using (eval_centered p b (fun i => v i - b i)).symm

private theorem eval_scale {p : MvPolynomial σ K} {n : ℕ} (h : p.IsHomogeneous n)
    (w : K) (q : σ → K) :
    eval (fun i => w * q i) p = w^n * eval q p := by
  classical
  rw [eval_eq, eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← h.degree_eq_sum_deg_support hr]
  ring

private theorem eval_subst (p : MvPolynomial σ K) (q : σ → K[X]) (t : K) :
    (eval₂Hom Polynomial.C q p).eval t = eval (fun i => (q i).eval t) p := by
  change (Polynomial.evalRingHom t) (p.eval₂ Polynomial.C q) = _
  rw [eval₂_comp_left]
  have h : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by
    ext z
    exact Polynomial.eval_C
  rw [h]
  rfl

noncomputable def clear (p : MvPolynomial σ K) (m : ℕ)
    (q : σ → K[X]) (d : K[X]) : K[X] :=
  ∑ n ∈ Finset.range (p.totalDegree+1),
    Polynomial.X^(n-m) * d^(p.totalDegree-n) *
      eval₂Hom Polynomial.C q (homogeneousComponent n p)

private theorem eval_clear (p : MvPolynomial σ K) (m : ℕ)
    (q : σ → K[X]) (d : K[X]) (t : K) :
    (clear p m q d).eval t =
      ∑ n ∈ Finset.range (p.totalDegree+1),
        t^(n-m) * d.eval t^(p.totalDegree-n) *
          eval (fun i => (q i).eval t) (homogeneousComponent n p) := by
  change (Polynomial.evalRingHom t) (clear p m q d) = _
  rw [clear,map_sum]
  apply Finset.sum_congr rfl
  intro n _
  simp only [map_mul,map_pow,Polynomial.coe_evalRingHom,Polynomial.eval_X,eval_subst]

private theorem eval_clear_zero (p : MvPolynomial σ K) {m : ℕ} (hm : m ≤ p.totalDegree)
    (h : ∀ n<m, homogeneousComponent n p = 0)
    (q : σ → K[X]) {d : K[X]} (hd : d.eval 0 = 1) :
    (clear p m q d).eval 0 =
      eval (fun i => (q i).eval 0) (homogeneousComponent m p) := by
  rw [eval_clear,Finset.sum_eq_single m]
  · simp [hd]
  · intro n _ hne
    by_cases hlt : n<m
    · simp [h n hlt]
    · have hsub : n-m ≠ 0 := by omega
      simp [zero_pow hsub]
  · intro hn
    exact (hn (Finset.mem_range.mpr (by omega))).elim

private theorem clear_power (t u : K) (hu : u ≠ 0)
    {D m n : ℕ} (hm : m ≤ n) (hn : n ≤ D) :
    u^D * (t/u)^n = t^m * t^(n-m) * u^(D-n) := by
  have h₁ : u^D = u^(D-n)*u^n := by rw [← pow_add,Nat.sub_add_cancel hn]
  have h₂ : t^m*t^(n-m) = t^n := by rw [← pow_add,Nat.add_comm,Nat.sub_add_cancel hm]
  rw [h₁,h₂,div_pow]
  field_simp

private theorem clear_eval_relation (p : MvPolynomial σ K) {m : ℕ}
    (h : ∀ n<m, homogeneousComponent n p = 0)
    (q : σ → K[X]) (d : K[X]) {t : K} (hd : d.eval t ≠ 0) :
    d.eval t ^ p.totalDegree * eval (fun i => (t/d.eval t) * (q i).eval t) p =
      t^m * (clear p m q d).eval t := by
  have he (v : σ → K) : eval v p =
      ∑ n ∈ Finset.range (p.totalDegree+1), eval v (homogeneousComponent n p) := by
    rw [← map_sum, sum_homogeneousComponent]
  rw [he,eval_clear,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hm : m≤n
  · rw [eval_scale (homogeneousComponent_isHomogeneous n p), ← mul_assoc,
      clear_power t (d.eval t) hd hm (by
        have h₁ := Finset.mem_range.mp hn
        omega)]
    ring
  · simp [h n (by omega : n<m)]

/-- Every direction at the same base record has a common-denominator
curve inside S. Division is used only on the nonzero denominator chart. -/
def ArcDirections (S : Set (σ → K)) (b : σ → K) : Prop :=
  ∀ v : σ → K, ∃ (q : σ → K[X]) (d : K[X]),
    d.eval 0 = 1 ∧ (∀ i, (q i).eval 0 = v i) ∧
    ∀ t : K, d.eval t ≠ 0 →
      (fun i => (t/d.eval t) * (q i).eval t + b i) ∈ S

/-- No nonzero polynomial vanishes on the actual record set.
This algebraic dominance test does not require analytic inversion. -/
theorem separates [Infinite K] {S : Set (σ → K)} {b : σ → K} (arcs : ArcDirections S b)
    (p : MvPolynomial σ K) (hp : p ≠ 0) : ∃ y ∈ S, eval y p ≠ 0 := by
  classical
  let f := centered p b
  have hf : f ≠ 0 := centered_ne_zero hp b
  have hex : ∃ n, homogeneousComponent n f ≠ 0 := by
    by_contra! h
    apply hf
    simpa [h] using (sum_homogeneousComponent f).symm
  let m := Nat.find hex
  have hmin : ∀ n<m, homogeneousComponent n f = 0 := by
    intro n hn
    by_contra h
    exact (not_le_of_gt hn) (Nat.find_min' hex h)
  have hm : homogeneousComponent m f ≠ 0 := Nat.find_spec hex
  have hmD : m ≤ f.totalDegree := by
    by_contra! h
    exact hm (homogeneousComponent_eq_zero m f h)
  have hv : ∃ v : σ → K, eval v (homogeneousComponent m f) ≠ 0 := by
    by_contra! h
    apply hm
    exact (homogeneousComponent_isHomogeneous m f).eq_zero_of_forall_eval_eq_zero h
  obtain ⟨v,hv⟩ := hv
  obtain ⟨q,d,hd,hq,hS⟩ := arcs v
  let g := clear f m q d
  have hg : g ≠ 0 := by
    intro h
    apply hv
    simpa [g, eval_clear_zero f hmD hmin q hd, hq] using congrArg (Polynomial.eval 0) h
  have hd' : d ≠ 0 := by
    intro h
    simp [h] at hd
  have hn : (Polynomial.X : K[X]) * d * g ≠ 0 :=
    mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero hd') hg
  have ht : ∃ t : K, (Polynomial.X * d * g).eval t ≠ 0 := by
    by_contra! h
    apply hn
    exact Polynomial.funext (by simpa using h)
  obtain ⟨t,ht⟩ := ht
  simp only [Polynomial.eval_mul,Polynomial.eval_X,mul_ne_zero_iff] at ht
  refine ⟨_,hS t ht.1.2,?_⟩
  intro h
  have hf0 : eval (fun i => (t/d.eval t) * (q i).eval t) f = 0 :=
    (eval_centered p b _).trans h
  have h₁ := clear_eval_relation f hmin q d ht.1.2
  rw [hf0,mul_zero] at h₁
  exact (mul_ne_zero (pow_ne_zero m ht.1.1) ht.2) h₁.symm

#print axioms centered_ne_zero
#print axioms separates
end RectangularH3.PaperDominance57
