import X2LongShiftDegree1237

namespace RectangularH3.X2
open Polynomial Matrix

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]

/-- §8.27(i),(ii): the penultimate coefficient vanishes and a zero last
coefficient forces the complete vector to vanish, on the same ideal interval. -/
theorem long_full_q1_carry1237 (S : Matrix I I k) (high : I → Bool)
    (q : ℕ) (hq : 2 ≤ q) (hS : Function.Injective S.mulVec)
    (d : I → ℕ) (hd : ∀ j, d j = if high j then q+1 else q)
    (F G : I → k[X]) (he : (longIdealMatrix1237 S d).mulVec G = F)
    (hF : ∀ i r, q+1 ≤ r → (F i).coeff r = 0) :
    (∀ i, (F i).coeff (q-1) = 0) ∧
      ((∀ i, (F i).coeff q = 0) → F = 0) := by
  have hdq (j : I) : q ≤ d j := by rw [hd]; split <;> omega
  have hdpos (j : I) : 0 < d j := by have := hdq j; omega
  have hG := long_shift_degree1237 S d hS hdpos F G he (q+1) hF
  have posG (j : I) (n : ℕ) (hn : 0<n) : (G j).coeff n = 0 := by
    apply hG
    have := hdq j
    omega
  have form (r : ℕ) (i : I) := long_ideal_coeff1237 S d G r i
  simp only [he] at form
  constructor
  · intro i
    have hr : ∀ j, ¬ d j ≤ q-1 := by intro j; have := hdq j; omega
    have hz : (fun j => if d j ≤ q-1 then (G j).coeff (q-1-d j) else (0:k)) = 0 := by
      funext j
      exact if_neg (hr j)
    simpa only [hz, Matrix.mulVec_zero, Pi.zero_apply, add_zero,
      posG i (q-1) (by omega)] using form (q-1) i
  · intro htop
    let v : I → k := fun j => (G j).coeff 0
    have hshift : (fun j => if d j ≤ q then (G j).coeff (q-d j) else 0) = v := by
      funext j
      rw [hd]
      cases hj : high j
      · simp [v]
      · have hzero : (G j).coeff 0 = 0 := by apply hG; simp [hd, hj]
        simp [v,hzero]
    have hmul : S.mulVec v = 0 := by
      funext i
      change S.mulVec v i = 0
      simpa only [hshift, htop i, posG i q (by omega), zero_add] using (form q i).symm
    have hv : v = 0 := hS (by rw [hmul, Matrix.mulVec_zero])
    have hGG : G = 0 := by
      funext j
      ext n
      cases n with
      | zero => exact congrFun hv j
      | succ n => exact posG j _ (Nat.zero_lt_succ _)
    simpa [hGG,Matrix.mulVec_zero] using he.symm

/-- §8.27(iii): the initial available support is in W, hence its U coordinates
are zero.  In width q+2 the penultimate coefficient again vanishes and the
highest coefficient determines the entire interval. -/
theorem long_full_q2_carry1237 (S : Matrix I I k) (high : I → Bool)
    (q : ℕ) (hq : 2 ≤ q) (hS : Function.Injective S.mulVec)
    (d : I → ℕ) (hd : ∀ j, d j = if high j then q+1 else q)
    (F G : I → k[X]) (he : (longIdealMatrix1237 S d).mulVec G = F)
    (hF : ∀ i r, q+2 ≤ r → (F i).coeff r = 0)
    (hHead : ∀ i, high i = false → (F i).coeff 0 = 0) :
    (∀ i, (F i).coeff q = 0) ∧
      ((∀ i, (F i).coeff (q+1) = 0) → F = 0) := by
  have hdq (j : I) : q ≤ d j := by rw [hd]; split <;> omega
  have hdpos (j : I) : 0 < d j := by have := hdq j; omega
  have hG := long_shift_degree1237 S d hS hdpos F G he (q+2) hF
  have bigG (j : I) (n : ℕ) (hn : 2≤n) : (G j).coeff n = 0 := by
    apply hG
    have := hdq j
    omega
  have form (r : ℕ) (i : I) := long_ideal_coeff1237 S d G r i
  simp only [he] at form
  have hu0 (j : I) (hj : high j = false) : (G j).coeff 0 = 0 := by
    have hn (l : I) : ¬ d l ≤ 0 := by have := hdpos l; omega
    have hz : (fun j => if d j ≤ 0 then (G j).coeff (0-d j) else (0:k)) = 0 := by
      funext j
      exact if_neg (hn j)
    simpa only [hz,Matrix.mulVec_zero,Pi.zero_apply,add_zero,hHead j hj]
      using (form 0 j).symm
  have hw1 (j : I) (hj : high j = true) : (G j).coeff 1 = 0 := by
    apply hG
    simp [hd,hj]
    omega
  constructor
  · intro i
    have hz : (fun j => if d j ≤ q then (G j).coeff (q-d j) else 0) = 0 := by
      funext j
      rw [hd]
      cases hj : high j <;> simp [hj,hu0]
    simpa only [hz,Matrix.mulVec_zero,Pi.zero_apply,add_zero,bigG i q hq] using form q i
  · intro htop
    let v : I → k := fun j => if high j then (G j).coeff 0 else (G j).coeff 1
    have hvform : (fun j => if d j ≤ q+1 then (G j).coeff (q+1-d j) else 0) = v := by
      funext j
      rw [hd]
      cases hj : high j <;> simp [hj,v]
    have hv : S.mulVec v = 0 := by
      funext i
      change S.mulVec v i = 0
      simpa only [hvform,htop i,bigG i (q+1) (by omega),zero_add] using (form (q+1) i).symm
    have hv0 : v = 0 := hS (by rw [hv, Matrix.mulVec_zero])
    have hGG : G = 0 := by
      funext j
      ext n
      have hz := congrFun hv0 j
      cases hj : high j
      · have h1 : (G j).coeff 1 = 0 := by simpa [v,hj] using hz
        cases n with
        | zero => exact hu0 j hj
        | succ n =>
          cases n with
          | zero => exact h1
          | succ n => exact bigG j _ (by omega)
      · have h0 : (G j).coeff 0 = 0 := by simpa [v,hj] using hz
        cases n with
        | zero => exact h0
        | succ n =>
          cases n with
          | zero => exact hw1 j hj
          | succ n => exact bigG j _ (by omega)
    simpa [hGG,Matrix.mulVec_zero] using he.symm

#print axioms long_full_q1_carry1237
#print axioms long_full_q2_carry1237
end RectangularH3.X2
