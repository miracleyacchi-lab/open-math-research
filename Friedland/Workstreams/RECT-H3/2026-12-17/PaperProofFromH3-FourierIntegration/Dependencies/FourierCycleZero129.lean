import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.NormNum

namespace RectangularH3.Fourier129

open scoped BigOperators

noncomputable def eventWeight (S T : ℕ → Prop) (j : ℕ) : ℤ := by
  classical
  exact (if S j then 1 else 0) - (if T j then 1 else 0)

/-- If a putative solution were nonzero at a source, propagation and the
signed window bound would prevent the next source ever occurring. -/
theorem source_zero_of_short_windows {K : Type*} [Field K]
    (S T : ℕ → Prop) (h A : ℕ → K) (p : ℕ) (hp : 0 < p)
    (hSper : ∀ j, S (j+p) ↔ S j) (hdisj : ∀ j, S j → ¬ T j)
    (hbound : ∀ j N, (∑ k ∈ Finset.range N, eventWeight S T (j+k)) ≤ 1)
    (hsink : ∀ j, T (j+1) → h j = 0 ∧ h (j+1) = 0)
    (hstep : ∀ j, ¬ S (j+1) → ¬ T (j+1) →
      A (j+1) ≠ 0 ∧ h (j+1) = A (j+1) * h j) :
    ∀ j, S j → h j = 0 := by
  classical
  intro j hs
  by_contra hn
  have go : ∀ N, h (j+N) ≠ 0 ∧
      (0 < N → ¬ S (j+N)) ∧
      ∑ k ∈ Finset.range (N+1), eventWeight S T (j+k) = 1 := by
    intro N
    induction N with
    | zero =>
      refine ⟨by simpa using hn, by omega, ?_⟩
      rw [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.add_zero,eventWeight,
        if_pos hs,if_neg (hdisj j hs)]
      norm_num
    | succ N ih =>
      obtain ⟨hN,_,hsum⟩ := ih
      have hT : ¬ T (j+(N+1)) := by
        intro ht
        have ht' : T (j+N+1) := by simpa [Nat.add_assoc] using ht
        exact hN (hsink (j+N) ht').1
      have hS : ¬ S (j+(N+1)) := by
        intro hss
        have hb := hbound j (N+1+1)
        rw [Finset.sum_range_succ,hsum] at hb
        simp [eventWeight,hss,hT] at hb
      have hstep' := hstep (j+N) (by simpa [Nat.add_assoc] using hS)
        (by simpa [Nat.add_assoc] using hT)
      refine ⟨?_, fun _ => hS, ?_⟩
      · simpa [Nat.add_assoc] using (show h (j+N+1) ≠ 0 by rw [hstep'.2]; exact mul_ne_zero hstep'.1 hN)
      · rw [Finset.sum_range_succ,hsum]
        simp [eventWeight,hS,hT]
  exact (go p).2.1 hp ((hSper j).2 hs)

/-- An infinite unfolding of a finite cyclic recurrence. Every source is
handled by the window lemma; all other cases use literal homogeneous
propagation, with a nontrivial return multiplier on a plain cycle. -/
theorem cyclic_zero {K : Type*} [Field K]
    (S T : ℕ → Prop) (h A : ℕ → K) (p : ℕ) (hp : 0 < p)
    (hSper : ∀ j, S (j+p) ↔ S j) (hTper : ∀ j, T (j+p) ↔ T j)
    (hhper : ∀ j, h (j+p) = h j)
    (hdisj : ∀ j, S j → ¬ T j)
    (hbound : ∀ j N, (∑ k ∈ Finset.range N, eventWeight S T (j+k)) ≤ 1)
    (hsink : ∀ j, T (j+1) → h j = 0 ∧ h (j+1) = 0)
    (hstep : ∀ j, ¬ S (j+1) → ¬ T (j+1) →
      A (j+1) ≠ 0 ∧ h (j+1) = A (j+1) * h j)
    (hreturn : (∀ j, ¬ S j) → (∀ j, ¬ T j) →
      (∏ k ∈ Finset.range p, A (k+1)) ≠ 1) :
    ∀ j, h j = 0 := by
  classical
  have hzS := source_zero_of_short_windows S T h A p hp hSper hdisj hbound hsink hstep
  have htail (j : ℕ) (hj : h j = 0) : ∀ m, h (j+m) = 0 := by
    intro m
    induction m with
    | zero => simpa using hj
    | succ m ih =>

      rw [← Nat.add_assoc]
      by_cases hs : S (j+m+1)
      · exact hzS _ hs
      by_cases ht : T (j+m+1)
      · exact (hsink _ ht).2
      rw [(hstep _ hs ht).2,ih,mul_zero]
  have hrepeat (j : ℕ) : ∀ q, h (j+q*p) = h j := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,hhper]
      exact ih
  have hof (z : ℕ) (hz : h z = 0) : ∀ j, h j = 0 := by
    intro j
    have hle : z ≤ j+z*p := by
      have := Nat.mul_le_mul_left z hp
      simp only [Nat.mul_one] at this
      omega
    have hz' := htail z hz (j+z*p-z)
    rwa [Nat.add_sub_of_le hle,hrepeat j z] at hz'
  by_cases hs : ∃ j, S j
  · obtain ⟨j,hj⟩ := hs
    exact hof j (hzS j hj)
  by_cases ht : ∃ j, T j
  · obtain ⟨j,hj⟩ := ht
    have hTp : T (j+p) := (hTper j).2 hj
    have he : j+p-1+1=j+p := by omega
    have hS : T (j+p-1+1) := he.symm ▸ hTp
    exact hof _ (hsink _ hS).1
  have hprod : ∀ N, h N = (∏ k ∈ Finset.range N, A (k+1)) * h 0 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [(hstep N (fun hc => hs ⟨N+1,hc⟩) (fun hc => ht ⟨N+1,hc⟩)).2,
        ih,Finset.prod_range_succ]
      ac_rfl
  have hv : h p = h 0 := by simpa using hhper 0
  have heq : (∏ k ∈ Finset.range p, A (k+1)) * h 0 = 1 * h 0 :=
    (hprod p).symm.trans (hv.trans (one_mul _).symm)
  have hn := hreturn (fun j hj => hs ⟨j,hj⟩) (fun j hj => ht ⟨j,hj⟩)
  by_cases hz : h 0 = 0
  · exact hof 0 hz
  exact (hn (mul_right_cancel₀ hz heq)).elim

#print axioms source_zero_of_short_windows
#print axioms cyclic_zero
end RectangularH3.Fourier129
