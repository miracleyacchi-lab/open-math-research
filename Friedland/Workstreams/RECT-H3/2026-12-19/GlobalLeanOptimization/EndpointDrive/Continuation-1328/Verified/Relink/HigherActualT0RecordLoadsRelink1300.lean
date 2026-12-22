import HigherActualT0JoinedKernelRelink1300

namespace RectangularH3.LowDeficit
open Module

variable {I Y W M J : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W]

/-- Recover each real row of the one linear record determined by the
actual scalar loads, not a separate choice of crossed-cell values. -/
noncomputable def higher_t0_load_row
    (B : Basis (M ⊕ J) ℂ (I → Y)) (load : J → W) (i : I) : Y →ₗ[ℂ] W :=
  (B.constr ℂ (Sum.elim (fun _ => 0) load)).comp (LinearMap.single ℂ (fun _ : I => Y) i)

/-- The load coordinates in HIGHER §3 determine exactly every normalized
scalar record on the whole domain, with the selected marks fixed and
each crossed cell shared. -/
theorem higher_t0_loads_exact_record
    (B : Basis (M ⊕ J) ℂ (I → Y)) (load : J → W) :
    (∀ m, higherRowSum (higher_t0_load_row B load) (B (.inl m)) = 0) ∧
    (∀ j, higherRowSum (higher_t0_load_row B load) (B (.inr j)) = load j) ∧
    ∀ C : (I → Y) →ₗ[ℂ] W,
      (∀ m, C (B (.inl m)) = 0) → (∀ j, C (B (.inr j)) = load j) →
      higherRowSum (higher_t0_load_row B load) = C := by
  let Q := B.constr ℂ (Sum.elim (fun _ => 0) load)
  have hh : higherRowSum (higher_t0_load_row B load) = Q := by
    apply LinearMap.ext
    intro v
    change (∑ i, ((Q.comp (LinearMap.single ℂ (fun _ : I => Y) i)).comp
      (LinearMap.proj i))) v = Q v
    simp only [LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,
      LinearMap.single_apply,← map_sum,Finset.univ_sum_single]
  rw [hh]
  refine ⟨?_,?_,?_⟩
  · intro m
    exact B.constr_basis ℂ (Sum.elim (fun _ => 0) load) (.inl m)
  · intro j
    exact B.constr_basis ℂ (Sum.elim (fun _ => 0) load) (.inr j)
  · intro C hm hj
    apply B.ext
    rintro (m|j)
    · exact (B.constr_basis ℂ (Sum.elim (fun _ => 0) load) (.inl m)).trans (hm m).symm
    · exact (B.constr_basis ℂ (Sum.elim (fun _ => 0) load) (.inr j)).trans (hj j).symm

#print axioms higher_t0_loads_exact_record
end RectangularH3.LowDeficit
