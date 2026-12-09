import ResearchVerification.Friedland.OddBorderPolynomial
import ResearchVerification.Friedland.BorderNormalForm

/-! Actual radial evaluations at the extra points give exactly the
divided-difference polynomial of the odd border construction. No generic
rank hypothesis or independent replacement of the shared factors. -/

namespace ResearchVerification.Friedland.OddBorderRadial

open scoped BigOperators
open BorderNormalForm
open OddBorderPolynomial

abbrev Old (s : ℕ) (D : Type) := Fin (s-1) ⊕ Option D

def yt {s : ℕ} {D : Type} (t : ℂ) : Old s D → ℂ
  | .inl b => t^(s+1+b.val)
  | .inr none => t^3
  | .inr (some _) => 0

def zt {s : ℕ} {D : Type} (t : ℂ) : Old s D → ℂ
  | .inl b => t^(b.val+3)
  | .inr none => t
  | .inr (some _) => 0

variable {D : Type} [Fintype D]

theorem zdiff (s : ℕ) (t x : ℂ) (p : Old s D → ℂ) :
    (∑ b, p b*(zt x b-zt t b)) =
      (x-t)*((∑ b : Fin (s-1), p (.inl b)*(dd t (b.val+3)).eval x)+p (.inr none)) := by
  simp only [Fintype.sum_sum_type,Fintype.sum_option,zt,sub_self,mul_zero,Finset.sum_const_zero,add_zero]
  rw [mul_add,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro b _
    calc
      _ = p (.inl b)*((x-t)*(dd t (b.val+3)).eval x) := by rw [dd_eval]
      _ = _ := by ring
  · ring

theorem ydiff (s : ℕ) (t x : ℂ) (q : Old s D → ℂ) :
    (∑ b, q b*(yt x b-yt t b)) =
      (x-t)*((∑ b : Fin (s-1), q (.inl b)*(dd t (s+1+b.val)).eval x)+
        q (.inr none)*(dd t 3).eval x) := by
  simp only [Fintype.sum_sum_type,Fintype.sum_option,yt,sub_self,mul_zero,Finset.sum_const_zero,add_zero]
  rw [mul_add,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro b _
    calc
      _ = q (.inl b)*((x-t)*(dd t (s+1+b.val)).eval x) := by rw [dd_eval]
      _ = _ := by ring
  · calc
      _ = q (.inr none)*((x-t)*(dd t 3).eval x) := by rw [dd_eval]
      _ = _ := by ring

/-- The exact evaluation identity, including the squared difference
factor, holds for every scalar node x and every normal-form slice. -/
theorem radial_identity (s : ℕ) (t x c : ℂ) (p q : Old s D → ℂ)
    (F : Axis (Old s D) → Axis (Old s D) → ℂ)
    (hform : ∀ j k, F j k = head t j*tail (zt t) p k+
      tail (yt t) q j*head (t^2) k+c*head t j*head (t^2) k) :
    BorderNormalForm.eval F (point x (yt x)) (point (x^2) (zt x)) =
      (x-t)^2*(equation s t c (p (.inr none)) (q (.inr none))
        (fun b => p (.inl b)) (fun b => q (.inl b))).eval x := by
  rw [evaluate_normal F t (t^2) (yt t) (zt t) p q c hform,
    zdiff s t x p,ydiff s t x q]
  simp only [equation,low,shifted,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_finset_sum]
  have H : (∑ b : Fin (s-1), q (.inl b)*((x+t)*(dd t (s+1+b.val)).eval x)) =
      (x+t)*(∑ b : Fin (s-1), q (.inl b)*(dd t (s+1+b.val)).eval x) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [H]
  ring

/-- At the other 2s distinct heads the actual radial equations force
the entire polynomial to vanish. The own-head equations are not used
as if they were independent extra equations. -/
theorem radial_polynomial_zero (s : ℕ) (hs : 3 ≤ s)
    (t c : ℂ) (p q : Old s D → ℂ)
    (F : Axis (Old s D) → Axis (Old s D) → ℂ)
    (hform : ∀ j k, F j k = head t j*tail (zt t) p k+
      tail (yt t) q j*head (t^2) k+c*head t j*head (t^2) k)
    (nodes : Fin (2*s) → ℂ) (hinj : Function.Injective nodes)
    (hne : ∀ i, nodes i≠t)
    (hrad : ∀ i, BorderNormalForm.eval F (point (nodes i) (yt (nodes i)))
      (point ((nodes i)^2) (zt (nodes i)))=0) :
    equation s t c (p (.inr none)) (q (.inr none))
      (fun b => p (.inl b)) (fun b => q (.inl b))=0 := by
  apply equation_zero_of_roots s hs _ _ _ _ _ _ nodes hinj
  intro i
  have H := hrad i
  rw [radial_identity s t (nodes i) c p q F hform] at H
  exact (mul_eq_zero.mp H).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr (hne i)))

#print axioms radial_identity
#print axioms radial_polynomial_zero

end ResearchVerification.Friedland.OddBorderRadial
