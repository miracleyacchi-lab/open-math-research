import Mathlib

/-! Faithful transfer of canonical paper §2.1: Cramer's rule on one
nonzero polynomial minor, equality on a cofinite set, and cancellation
of all finite denominator roots. No geometric genericity assertion is
made here. This draft requires elaboration and kernel verification. -/
namespace ResearchVerification.Friedland.RectH2.PolynomialEvaluationRegularity

open Polynomial Matrix
open scoped BigOperators

abbrev P := Polynomial ℂ
variable {I J : Type} [Fintype J]

/-- Evaluation of the actual polynomial matrix-vector product. -/
theorem eval_mulVec (H : Matrix I J P) (v : J → P) (s : ℂ) (i : I) :
    ((H.mulVec v) i).eval s =
      ((H.map (fun p => p.eval s)).mulVec (fun j => (v j).eval s)) i := by
  exact Matrix.map_mulVec (Polynomial.evalRingHom s) H v i

/-- A polynomial identity valid off a finite exceptional set is exact. -/
theorem eq_of_eval_off_finite (a b : P) (E : Set ℂ) (hE : E.Finite)
    (h : ∀ s ∉ E, a.eval s = b.eval s) : a = b := by
  have hz : a - b = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply hE.infinite_compl.mono
    intro s hs
    change (a - b).eval s = 0
    rw [Polynomial.eval_sub, h s hs, sub_self]
  exact sub_eq_zero.mp hz

/-- Every finite root of a common denominator is a root of every
numerator: this is exactly where full pointwise column rank is used. -/
theorem numerator_root (H : Matrix I J P) (F : I → P)
    (p : P) (v : J → P) (s : ℂ) (hp : p.IsRoot s)
    (hH : Function.Injective ((H.map (fun z => z.eval s)).mulVec))
    (heq : ∀ i, p * F i = (H.mulVec v) i) :
    ∀ j, (v j).IsRoot s := by
  have hzero : (H.map (fun z => z.eval s)).mulVec (fun j => (v j).eval s) = 0 := by
    funext i
    have hi := congrArg (Polynomial.eval s) (heq i)
    rw [Polynomial.eval_mul, eval_mulVec] at hi
    change p.eval s = 0 at hp
    rw [hp, zero_mul] at hi
    exact hi.symm
  have hv := hH (hzero.trans (Matrix.mulVec_zero _).symm)
  intro j
  exact congrFun hv j

/-- Cancel all factors of a nonzero polynomial denominator over ℂ.
Induction on a degree bound retains the same H and F. This is the
paper's no-finite-poles argument expressed without a choice of a
particular rational-function representation. -/
theorem remove_denominator (H : Matrix I J P) (F : I → P)
    (hH : ∀ s : ℂ, Function.Injective ((H.map (fun z => z.eval s)).mulVec))
    (p : P) (hp : p ≠ 0) (v : J → P)
    (heq : ∀ i, p * F i = (H.mulVec v) i) :
    ∃ w : J → P, H.mulVec w = F := by
  classical
  have constant_case : ∀ p : P, p.natDegree = 0 → p ≠ 0 →
      ∀ v : J → P, (∀ i, p * F i = (H.mulVec v) i) →
      ∃ w : J → P, H.mulVec w = F := by
        intro p hz hp v heq
        have hc : p = C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hz
        have ha : p.coeff 0 ≠ 0 := by
          intro h
          apply hp
          rw [hc, h, map_zero]
        let w : J → P := fun j => C ((p.coeff 0)⁻¹) * v j
        refine ⟨w, ?_⟩
        have hw : w = C ((p.coeff 0)⁻¹) • v := rfl
        rw [hw, Matrix.mulVec_smul]
        funext i
        change C ((p.coeff 0)⁻¹) * (H.mulVec v) i = F i
        have hone : C ((p.coeff 0)⁻¹) * p = 1 := by
          calc
            C ((p.coeff 0)⁻¹) * p = C ((p.coeff 0)⁻¹) * C (p.coeff 0) :=
              congrArg (fun t => C ((p.coeff 0)⁻¹) * t) hc
            _ = 1 := by rw [← map_mul, inv_mul_cancel₀ ha, map_one]
        rw [← heq i, ← mul_assoc, hone, one_mul]
  have step : ∀ n : ℕ, ∀ p : P, p.natDegree ≤ n → p ≠ 0 →
      ∀ v : J → P, (∀ i, p * F i = (H.mulVec v) i) →
      ∃ w : J → P, H.mulVec w = F := by
    intro n
    induction n with
    | zero =>
      intro p hn hp v heq
      exact constant_case p (Nat.le_zero.mp hn) hp v heq
    | succ n ih =>
      intro p hn hp v heq
      by_cases hz : p.natDegree = 0
      · exact constant_case p hz hp v heq
      · have hd : p.degree ≠ 0 := by
          intro hd
          have hC := Polynomial.eq_C_of_degree_eq_zero hd
          have hn0 : p.natDegree = 0 := by
            rw [hC, Polynomial.natDegree_C]
          exact hz hn0
        obtain ⟨s, hs⟩ := IsAlgClosed.exists_root p hd
        obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hs
        have hq0 : q ≠ 0 := by
          intro h
          apply hp
          rw [hq, h, mul_zero]
        have hlin : (X - C s : P) ≠ 0 := by
          intro h
          have hdeg := congrArg Polynomial.natDegree h
          simp [Polynomial.natDegree_X_sub_C] at hdeg
        have hdeg : q.natDegree ≤ n := by
          have h := Polynomial.natDegree_mul hlin hq0
          rw [← hq, Polynomial.natDegree_X_sub_C] at h
          omega
        have hv : ∀ j, X - C s ∣ v j := fun j =>
          Polynomial.dvd_iff_isRoot.mpr (numerator_root H F p v s hs (hH s) heq j)
        choose w hw using hv
        have hwv : v = (X - C s) • w := by
          funext j
          exact hw j
        have hnext : ∀ i, q * F i = (H.mulVec w) i := by
          intro i
          have hi := heq i
          rw [hq, hwv, Matrix.mulVec_smul, mul_assoc] at hi
          change (X - C s) * (q * F i) = (X - C s) * (H.mulVec w) i at hi
          exact mul_left_cancel₀ hlin hi
        exact ih q hdeg hq0 w hnext
  exact step p.natDegree p le_rfl hp v heq

section Minor
variable [DecidableEq J]

/-- Select the same row minor for the whole polynomial matrix. -/
def selected (H : Matrix I J P) (pick : J → I) : Matrix J J P :=
  fun j k => H (pick j) k

/-- Cramer's rule with a fixed polynomial denominator. The minor is
not allowed to change with s, and no division at its roots is used. -/
theorem cramer_identity (H : Matrix I J P) (F : I → P) (pick : J → I)
    (E : Set ℂ) (hE : E.Finite)
    (hpoint : ∀ s ∉ E, ∃ c : J → ℂ,
      (H.map (fun z => z.eval s)).mulVec c = fun i => (F i).eval s) :
    let M := selected H pick
    let v := M.adjugate.mulVec (F ∘ pick)
    ∀ i, M.det * F i = (H.mulVec v) i := by
  classical
  dsimp only
  intro i
  apply eq_of_eval_off_finite _ _ E hE
  intro s hs
  obtain ⟨c, hc⟩ := hpoint s hs
  let ev : P →+* ℂ := Polynomial.evalRingHom s
  let M := selected H pick
  let M' := M.map ev
  have hM : M'.mulVec c = fun j => (F (pick j)).eval s := by
    funext j
    exact congrFun hc (pick j)
  have hadj : M'.adjugate.mulVec (fun j => (F (pick j)).eval s) = M'.det • c := by
    rw [← hM, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hve : (fun j => ((M.adjugate.mulVec (F ∘ pick)) j).eval s) = M'.det • c := by
    funext j
    rw [eval_mulVec]
    have hm : M.adjugate.map (fun z => z.eval s) = M'.adjugate :=
      ev.map_adjugate M
    rw [hm]
    exact congrFun hadj j
  change (M.det * F i).eval s = (H.mulVec (M.adjugate.mulVec (F ∘ pick)) i).eval s
  rw [Polynomial.eval_mul, eval_mulVec, hve, Matrix.mulVec_smul, hc]
  change ev M.det * (F i).eval s = M'.det * (F i).eval s
  rw [ev.map_det]

/-- Pointwise inclusion outside finitely many nodes implies polynomial
inclusion, with the paper's full-rank-at-all-finite-points hypothesis.
A nonzero row minor is supplied by the full-column-rank chart; its
selection from that chart is a separate finite linear-algebra step. -/
theorem polynomial_membership (H : Matrix I J P) (F : I → P) (pick : J → I)
    (hminor : (selected H pick).det ≠ 0)
    (hH : ∀ s : ℂ, Function.Injective ((H.map (fun z => z.eval s)).mulVec))
    (E : Set ℂ) (hE : E.Finite)
    (hpoint : ∀ s ∉ E, ∃ c : J → ℂ,
      (H.map (fun z => z.eval s)).mulVec c = fun i => (F i).eval s) :
    ∃ w : J → P, H.mulVec w = F := by
  exact remove_denominator H F hH (selected H pick).det hminor
    ((selected H pick).adjugate.mulVec (F ∘ pick)) (cramer_identity H F pick E hE hpoint)
end Minor

#print axioms eval_mulVec
#print axioms eq_of_eval_off_finite
#print axioms numerator_root
#print axioms remove_denominator
#print axioms cramer_identity
#print axioms polynomial_membership
end ResearchVerification.Friedland.RectH2.PolynomialEvaluationRegularity
