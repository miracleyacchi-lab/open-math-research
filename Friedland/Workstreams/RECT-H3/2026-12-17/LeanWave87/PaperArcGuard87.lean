import PaperArcNormalize87

/-! Attach additional genuine open conditions to a common rational
denominator without changing the centered first jets or the actual values. -/
namespace RectangularH3.Paper
open Polynomial
open scoped Polynomial
variable {K I : Type*} [Field K]

theorem regular_arcs_guarded87 {S : Set (I → K)} {b : I → K}
    (arcs : ∀ v : I → K, ∃ (n : I → K[X]) (d g : K[X]),
       d.eval 0 ≠ 0 ∧ g.eval 0 ≠ 0 ∧ (∀ i, (n i).eval 0 = 0) ∧
       (∀ i, (n i).derivative.eval 0 / d.eval 0 = v i) ∧
       ∀ t, d.eval t ≠ 0 → g.eval t ≠ 0 →
          (fun i => (n i).eval t / d.eval t + b i) ∈ S) :
    PaperDominance57.ArcDirections S b := by
  apply regular_arcs_directions87
  intro v
  obtain ⟨n,d,g,hd,hg,h0,h1,hs⟩ := arcs v
  refine ⟨fun i => n i*g,d*g,by simpa using mul_ne_zero hd hg,
      fun i => by simp [h0 i],fun i => ?_,fun t ht => ?_⟩
  · rw [derivative_mul]
    simp only [eval_add,eval_mul,h0 i,zero_mul,add_zero]
    rw [mul_div_mul_right _ _ hg, h1 i]
  · have hdg : d.eval t ≠ 0 ∧ g.eval t ≠ 0 := by
      simpa only [eval_mul,mul_ne_zero_iff] using ht
    simpa only [eval_mul,mul_div_mul_right _ _ hdg.2] using hs t hdg.1 hdg.2

#print axioms regular_arcs_guarded87
end RectangularH3.Paper
