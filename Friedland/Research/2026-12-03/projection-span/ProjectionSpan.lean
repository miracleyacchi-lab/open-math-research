import Mathlib

/-!
  UNCOMPILED helper candidate, not a Left to Solve submission.
  The accompanying paper proof uses these three elementary statements.
  No claim of Lean kernel acceptance is made.
-/

namespace FriedlandProjectionSpan

open scoped BigOperators

/-- A linear projection commutes with taking the linear span of a set.
No density or surjectivity of the projection on the set is assumed. -/
theorem span_image_eq_map_span {𝕜 U V : Type*} [Field 𝕜]
    [AddCommGroup U] [Module 𝕜 U] [AddCommGroup V] [Module 𝕜 V]
    (P : U →ₗ[𝕜] V) (S : Set U) :
    Submodule.span 𝕜 (P '' S) =
      Submodule.map P (Submodule.span 𝕜 S) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, Submodule.subset_span hx, rfl⟩
  · have h : Submodule.span 𝕜 S ≤
        Submodule.comap P (Submodule.span 𝕜 (P '' S)) := by
      apply Submodule.span_le.mpr
      intro x hx
      exact Submodule.subset_span ⟨x, hx, rfl⟩
    rintro _ ⟨x, hx, rfl⟩
    exact h hx

/-- Unique pivot evaluations force all coefficients outside the chosen receiver
 to be zero. The evaluations may be different for different receivers. -/
theorem separated_pivots_coefficients_zero {𝕜 U ι : Type*} [Field 𝕜]
    [AddCommGroup U] [Module 𝕜 U] [Fintype ι] [DecidableEq ι]
    (I : Finset ι) (H : ι → U) (ev : ι → U →ₗ[𝕜] 𝕜)
    (hdiag : ∀ i ∉ I, ev i (H i) ≠ 0)
    (hoff : ∀ i ∉ I, ∀ j, j ≠ i → ev i (H j) = 0)
    (w : ι → 𝕜)
    (hzero : ∀ i ∉ I, ev i (∑ j, w j • H j) = 0) :
    ∀ i ∉ I, w i = 0 := by
  classical
  intro i hi
  have hz : (∑ j, w j * ev i (H j)) = 0 := by
    simpa only [map_sum, map_smul, smul_eq_mul] using hzero i hi
  have heq : (∑ j : ι, w j * ev i (H j)) = w i * ev i (H i) := by
    apply Finset.sum_eq_single i
    · intro j _ hj
      rw [hoff i hi j hj, mul_zero]
    · simp
  exact (mul_eq_zero.mp (heq.symm.trans hz)).resolve_right (hdiag i hi)

/-- Verify every Hall neighbourhood inequality from the total capacity,
single-owner capacity, and pairwise disjoint forbidden sets. This does not
itself invoke a particular version of the matching-existence theorem. -/
theorem hall_of_disjoint_forbidden {ι τ κ : Type*}
    [Fintype ι] [DecidableEq ι] [DecidableEq τ] [DecidableEq κ]
    (owner : ι → τ) (P : Finset κ) (blocked : τ → Finset κ)
    (hd : ∀ t u, t ≠ u → Disjoint (blocked t) (blocked u))
    (htotal : Fintype.card ι ≤ P.card)
    (hcounts : ∀ t, (Finset.univ.filter (fun i => owner i = t)).card ≤
      (P \ blocked t).card) :
    ∀ S : Finset ι, S.card ≤ (S.biUnion (fun i => P \ blocked (owner i))).card := by
  classical
  intro S
  by_cases hS : S = ∅
  · simp [hS]
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    by_cases hconst : ∀ j ∈ S, owner j = owner i
    · have hs : S ⊆ Finset.univ.filter (fun j => owner j = owner i) := by
        intro j hj
        simp [hconst j hj]
      have hu : (P \ blocked (owner i)) ⊆
          S.biUnion (fun j => P \ blocked (owner j)) := by
        intro x hx
        exact Finset.mem_biUnion.mpr ⟨i, hi, hx⟩
      exact le_trans (Finset.card_le_card hs)
        (le_trans (hcounts (owner i)) (Finset.card_le_card hu))
    · push_neg at hconst
      obtain ⟨j, hj, hneq⟩ := hconst
      have hu : P ⊆ S.biUnion (fun k => P \ blocked (owner k)) := by
        intro x hx
        by_cases hxi : x ∈ blocked (owner i)
        · have hxj : x ∉ blocked (owner j) := by
            intro h
            exact (Finset.disjoint_left.mp (hd (owner i) (owner j) (Ne.symm hneq))) hxi h
          exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_sdiff.mpr ⟨hx, hxj⟩⟩
        · exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_sdiff.mpr ⟨hx, hxi⟩⟩
      have hs : S.card ≤ Fintype.card ι := by
        simpa using (Finset.card_le_card (Finset.subset_univ S))
      exact le_trans hs (le_trans htotal (Finset.card_le_card hu))

/-- Polynomial arithmetic for the family m=4q+5 (q≥0).
The integers are used to avoid truncating subtraction. This lemma verifies
arithmetic only: it does not establish any tensor rank assertion. -/
theorem family_arithmetic (q : ℤ) (hq : 0 ≤ q) :
    let m : ℤ := 4*q+5
    let a := 2*m+4
    let b := (2*m+1)*(2*q+4)
    let c := b+m+7
    let l := 8*q^2+29*q+28
    let r := (2*m+1)*l
    let s := a+b-2
    let x := 8*q^2+31*q+28
    let U := m*(m-1)
    let V := m*(m+1)
    let Q := b-2*m-1
    c = 2*l ∧ s = 2*x ∧
    r*(s+c) = a*b*c ∧
    (a-m)*(b-m)-(r-m) = U+x ∧
    (a-m-1)*(b-m-1)-(r-m-1) = V-x ∧
    0 < V-x ∧ 2*m < x ∧
    a-m-1 ≥ m+1 ∧ b ≥ 4*m+2 ∧ r ≥ 4*m+2 ∧
    V ≤ Q ∧ x ≤ Q-m ∧ V-x ≤ Q-m-1 ∧
    a ≤ b ∧ b ≤ c ∧ c ≤ (a-1)*(b-1) := by
  dsimp
  have h2 : 0 ≤ q^2 := sq_nonneg q
  have h3 : 0 ≤ q^3 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | ring | nlinarith [hq, h2, h3]

end FriedlandProjectionSpan
