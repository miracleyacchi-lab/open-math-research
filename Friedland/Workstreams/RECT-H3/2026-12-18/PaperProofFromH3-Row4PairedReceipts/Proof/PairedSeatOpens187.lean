import PairedSeatCertificate186

namespace RectangularH3.SmallWide.Paired186
open Matrix MvPolynomial RectangularH3.SmallWide.Split154 RectangularH3.FirstAxes.SixOne

/-- Finite seat ranks can be certified at different parameter values.
A product of nonzero rank minors then has a nonzero evaluation in the
single shared parameter space. -/
theorem common_matrix_rank {I : Type*} [Fintype I] {V : Type*}
    {m n : Type*} [Fintype m] [Fintype n]
    (A : I → Matrix m n (MvPolynomial V ℂ))
    (h : ∀ s, ∃ x : V → ℂ, Function.Surjective (((A s).map (eval x)).mulVec)) :
    ∃ x : V → ℂ, ∀ s, Function.Surjective (((A s).map (eval x)).mulVec) := by
  classical
  have ho (s : I) : ∃ Q : MvPolynomial V ℂ, Q ≠ 0 ∧
      ∀ x : V → ℂ, eval x Q ≠ 0 →
        Function.Surjective (((A s).map (eval x)).mulVec) := by
    obtain ⟨x,hx⟩ := h s
    obtain ⟨Q,hQ,hR⟩ := receiver_open_witness (A s) x hx
    exact ⟨Q,fun hz => hQ (by simp [hz]),hR⟩
  choose Q hne hvalid using ho
  have hq : (∏ s, Q s) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ => hne s
  have hex : ∃ x : V → ℂ, eval x (∏ s, Q s) ≠ 0 := by
    by_contra! hn
    exact hq (MvPolynomial.funext fun x => by rw [hn,map_zero])
  obtain ⟨x,hx⟩ := hex
  rw [map_prod] at hx
  exact ⟨x,fun s => hvalid s x (Finset.prod_ne_zero_iff.mp hx s (Finset.mem_univ _))⟩

#print axioms common_matrix_rank
end RectangularH3.SmallWide.Paired186
