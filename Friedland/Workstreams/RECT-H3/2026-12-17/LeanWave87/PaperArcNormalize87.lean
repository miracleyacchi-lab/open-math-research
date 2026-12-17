import PaperDominance57
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div

/-! Convert actual regular fractions with a centered first jet to the
polynomial arcs expected by the checked lowest-degree dominance criterion. -/
namespace RectangularH3.Paper
open scoped Polynomial
open Polynomial
variable {K I : Type*} [Field K]

theorem normalize_centered_arc87 (n : I → K[X]) (d : K[X])
    (hd : d.eval 0 ≠ 0) (hn : ∀ i, (n i).eval 0 = 0) :
    ∃ (q : I → K[X]) (d' : K[X]), d'.eval 0 = 1 ∧
      (∀ i, (q i).eval 0 = (n i).derivative.eval 0 / d.eval 0) ∧
      ∀ t, d'.eval t ≠ 0 →
        d.eval t ≠ 0 ∧ ∀ i, (t / d'.eval t) * (q i).eval t = (n i).eval t / d.eval t := by
  classical
  have hx (i : I) : (X : K[X]) ∣ n i :=
    X_dvd_iff.mpr ((coeff_zero_eq_eval_zero (n i)).trans (hn i))
  choose u hu using hx
  have hu0 (i : I) : (n i).derivative.eval 0 = (u i).eval 0 := by
    rw [hu i,derivative_mul]
    simp
  refine ⟨fun i => C (d.eval 0)⁻¹ * u i, C (d.eval 0)⁻¹ * d, ?_, ?_, ?_⟩
  · simp [hd]
  · intro i
    simp only [eval_mul,eval_C,hu0,div_eq_mul_inv,mul_comm]
  · intro t ht
    have hdt : d.eval t ≠ 0 := by
      intro h
      apply ht
      simp [h]
    refine ⟨hdt,fun i => ?_⟩
    rw [hu i]
    simp only [eval_mul,eval_C,eval_X]
    field_simp

theorem regular_arcs_directions87 {S : Set (I → K)} {b : I → K}
    (arcs : ∀ v : I → K, ∃ (n : I → K[X]) (d : K[X]),
       d.eval 0 ≠ 0 ∧ (∀ i, (n i).eval 0 = 0) ∧
       (∀ i, (n i).derivative.eval 0 / d.eval 0 = v i) ∧
       ∀ t, d.eval t ≠ 0 → (fun i => (n i).eval t / d.eval t + b i) ∈ S) :
    PaperDominance57.ArcDirections S b := by
  intro v
  obtain ⟨n,d,hd,hn,hv,hs⟩ := arcs v
  obtain ⟨q,e,he,hq,h⟩ := normalize_centered_arc87 n d hd hn
  refine ⟨q,e,he,fun i => (hq i).trans (hv i),fun t ht => ?_⟩
  obtain ⟨ht',eq⟩ := h t ht
  simpa only [eq] using hs t ht'

#print axioms normalize_centered_arc87
#print axioms regular_arcs_directions87
end RectangularH3.Paper
