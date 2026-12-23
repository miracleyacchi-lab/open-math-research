import EvenDivisorPaperBasis1302
namespace RectangularH3.EvenDivisor
open scoped BigOperators
open Polynomial

/-- §6.15 coefficient extraction with exactly the labels that are provided
by the cyclic interpolation proof. No restriction to a special root set. -/
theorem paper_moment_frame1302 {m : ℕ} (t : Fin m→ℂ) (ht : Function.Injective t) :
    ∃ w : Fin m→Fin m→ℂ,
      ∀ a : Fin m, ∀ s h : ℕ, s<m → h≤a.val →
        (∑ i,t i^h*paperP1302 t s (t i)*w a i)=
          if s+h=a.val then 1 else 0 := by
  classical
  choose w hw using fun a : Fin m =>
    paperP_surjective1302 t ht (fun s=>if s=a then 1 else 0)
  refine ⟨w,?_⟩
  intro a s h
  induction h generalizing s with
  | zero =>
    intro hs _
    simpa [Fin.ext_iff] using congrFun (hw a) ⟨s,hs⟩
  | succ h ih =>
    intro hs ha
    have hz : (∑ i,t i^h*w a i)=0 := by
      have e:=ih 0 (by omega) (by omega)
      simpa [paperP_zero1302,show h≠a.val by omega] using e
    have hstep (i : Fin m) :
        t i^(h+1)*paperP1302 t s (t i)*w a i =
          t i^h*paperP1302 t (s+1) (t i)*w a i -
          (paperH1302 t).coeff (m-(s+1))*(t i^h*w a i) := by
      rw [paperP_step1302 t s hs,pow_succ]
      ring
    simp_rw [hstep]
    rw [Finset.sum_sub_distrib,←Finset.mul_sum,hz,mul_zero,sub_zero]
    by_cases hnext : s+1<m
    · simpa [show s+1+h=s+(h+1) by omega] using ih (s+1) hnext (by omega)
    · have hlast : s+1=m := by omega
      simp_rw [hlast,paperP_last1302,mul_zero,zero_mul,Finset.sum_const_zero]
      exact (if_neg (show s+(h+1)≠a.val by omega)).symm

/-- V24 §6.159: exact completed divided difference on the chosen
arbitrary t_i. -/
theorem paper_divided_moment1302 {m : ℕ} (t : Fin m→ℂ) (w : Fin m→Fin m→ℂ)
    (hw : ∀ a : Fin m, ∀ s h : ℕ, s<m → h≤a.val →
        (∑ i,t i^h*paperP1302 t s (t i)*w a i)=
          if s+h=a.val then 1 else 0)
    (a : Fin m) (s u : ℕ) (hs:s<m) (hu:u-1≤a.val)
    (i : Fin m) :
    (∑ j,(∑ h ∈ Finset.range u,t i^(u-1-h)*t j^h)*paperP1302 t s (t j)*w a j) =
      if s≤a.val ∧ a.val-s<u then t i^(u-1-(a.val-s)) else 0 := by
  classical
  calc
    _ = ∑ h ∈ Finset.range u,t i^(u-1-h)*(∑ j,t j^h*paperP1302 t s (t j)*w a j) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ h ∈ Finset.range u,t i^(u-1-h)*(if s+h=a.val then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro h hh
      rw [hw a s h hs (by have := Finset.mem_range.mp hh; omega)]
    _ = _ := by
      by_cases hc : s≤a.val ∧ a.val-s<u
      · rw [if_pos hc, Finset.sum_eq_single (a.val-s)]
        · simp [show s+(a.val-s)=a.val by omega]
        · intro h hh hn
          simp [show s+h≠a.val by omega]
        · intro hn
          exact (hn (Finset.mem_range.mpr hc.2)).elim
      · rw [if_neg hc]
        apply Finset.sum_eq_zero
        intro h hh
        have := Finset.mem_range.mp hh
        simp [show s+h≠a.val by omega]

#print axioms paper_moment_frame1302
#print axioms paper_divided_moment1302
end RectangularH3.EvenDivisor
