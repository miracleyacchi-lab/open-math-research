import ElevenSixGraphSelection

namespace RectangularH3.ElevenCore

open Filter Set

/-- A polynomial condition is dense if every line from a proposed
center to a nonvanishing witness has a nonzero polynomial restriction. -/
theorem dense_of_line_polynomial
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (f : V → ℂ) (w : V) (hw : f w ≠ 0)
    (hl : ∀ x : V, ∃ p : Polynomial ℂ, ∀ t : ℂ,
      p.eval t = f (x + t • (w-x))) :
    Dense {x | f x ≠ 0} := by
  classical
  intro x
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨p,hp⟩ := hl x
  have h1 : p.eval 1 = f w := by simpa using hp 1
  have hn : p ≠ 0 := by
    intro h
    exact hw (by simpa [h] using h1.symm)
  let g : ℂ → V := fun t => x + t • (w-x)
  have hc : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
  have ho : IsOpen (g ⁻¹' Metric.ball x ε) := Metric.isOpen_ball.preimage hc
  have hz : (0 : ℂ) ∈ g ⁻¹' Metric.ball x ε := by simp [g,hε]
  have hi : (g ⁻¹' Metric.ball x ε).Infinite :=
    ho.infinite ⟨0,hz⟩
  obtain ⟨t,ht,hr⟩ := hi.exists_notMem_finset p.roots.toFinset
  have hne : p.eval t ≠ 0 := by
    intro he
    exact hr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr he))
  exact ⟨g t,by simpa [g,← hp t] using hne,by simpa [Metric.mem_ball,dist_comm] using ht⟩

theorem finite_dense_open_conditions
    {V J : Type*} [TopologicalSpace V] [Fintype J]
    (G : J → Set V) (ho : ∀ j, IsOpen (G j)) (hd : ∀ j, Dense (G j)) :
    Dense {v | ∀ j, v ∈ G j} := by
  classical
  have h : ∀ s : Finset J, Dense (⋂ j ∈ s, G j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.set_biInter_insert]
      exact (hd j).inter_of_isOpen_left (ho j) ih
  simpa using h Finset.univ

#print axioms dense_of_line_polynomial
end RectangularH3.ElevenCore
