import ProjectiveStackOpen141

/-! The actual nonradial stacked-rank test is equivariant under the
permutation of the original physical labels. No independent chart or
conormal is chosen to propagate a witness from one label to any other. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module
noncomputable section
variable {K I A B C : Type*} [Field K]
  [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq I] [DecidableEq A] [DecidableEq B] [DecidableEq C]

def permuteMarkedState141 (e : Equiv.Perm I) (s : MarkedState141 K I A B C) :
    MarkedState141 K I A B C :=
  ⟨s.x ∘ e,s.y ∘ e,s.z ∘ e,s.f⟩

omit [Fintype I] [Fintype A] [Fintype B] [Fintype C] [DecidableEq I] in
theorem permuted_jacobian141 (e : Equiv.Perm I) (s : MarkedState141 K I A B C) :
    (permuteMarkedState141 e s).jac =
      s.jac.submatrix (e.prodCongr (Equiv.refl _)) (Equiv.refl _) := rfl

omit [Fintype I] [DecidableEq I] in
theorem permuted_good141 (e : Equiv.Perm I) (s : MarkedState141 K I A B C) (d : ℕ)
    (h : s.good d) : (permuteMarkedState141 e s).good d := by
  refine ⟨by rw [permuted_jacobian141,Matrix.rank_submatrix,h.1],?_⟩
  change (permuteMarkedState141 e s).jac*s.f=0
  rw [permuted_jacobian141]
  ext p q
  simpa [Matrix.mul_apply] using congrFun (congrFun h.2 ((e.prodCongr (Equiv.refl _)) p)) q

omit [Fintype I] [Fintype A] [Fintype B] [Fintype C] in
theorem permuted_stack141 (e : Equiv.Perm I) (s : MarkedState141 K I A B C) (i : I) :
    actualStackMatrix141 (permuteMarkedState141 e s) i =
      (actualStackMatrix141 s (e i)).submatrix
        (Equiv.refl _) ((e.prodCongr (Equiv.refl _)).sumCongr e) := by
  ext (p|p) (q|j)
  · simp [actualStackMatrix141,permuted_jacobian141]
  · rfl
  · have h : e q.1=e i ↔ q.1=i := e.injective.eq_iff
    simp [actualStackMatrix141,pairReadout141,permuteMarkedState141,h]
  · rfl

omit [Fintype A] [Fintype B] [Fintype C] [DecidableEq I] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem permuted_radial_span_dim141 (e : Equiv.Perm I) (s : MarkedState141 K I A B C) :
    finrank K (actualRadialSpan139 (permuteMarkedState141 e s).x (permuteMarkedState141 e s).y) =
      finrank K (actualRadialSpan139 s.x s.y) := by
  have h (r : MarkedState141 K I A B C) :
      (radialReadout141 r).rank = finrank K (actualRadialSpan139 r.x r.y) := by
    rw [Matrix.rank,show (radialReadout141 r).mulVecLin = radialLinear140 r.x r.y from rfl,
      radial_linear_range140]
  rw [← h,← h]
  change ((radialReadout141 s).submatrix (Equiv.refl _) e).rank=(radialReadout141 s).rank
  rw [Matrix.rank_submatrix]

theorem actual_each_label_stack_witness141 (d n : ℕ) (s : MarkedState141 K I A B C)
    (h : s.good d) (i : I) (hi : n≤(actualStackMatrix141 s i).rank) :
    ∀ j : I, ∃ t : MarkedState141 K I A B C, t.good d ∧ n≤(actualStackMatrix141 t j).rank := by
  intro j
  let e := Equiv.swap j i
  have he : e j=i := Equiv.swap_apply_left _ _
  refine ⟨permuteMarkedState141 e s,permuted_good141 e s d h,?_⟩
  rwa [permuted_stack141,Matrix.rank_submatrix,he]

#print axioms actual_each_label_stack_witness141
end
end RectangularH3.Projective
