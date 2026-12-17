import SixOneCycleMatrix133
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.GroupTheory.Perm.Support

/-! Exact determinant of the G49A weighted cycle, including fixed blocks.
No root or rank property is postulated. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators Matrix
open Matrix Polynomial
noncomputable section
variable {F : Type*} [Field F] {I : Type*} [Fintype I] [DecidableEq I]

def OrbitAll (σ : Equiv.Perm I) : Prop :=
  ∀ i j : I, ∃ k : ℕ, (σ^k) i = j

omit [Fintype I] [DecidableEq I] in
theorem orbit_all_choices {σ τ : Equiv.Perm I} (ho : OrbitAll σ)
    (hchoice : ∀ i, τ i=i ∨ τ i=σ i) : τ=1 ∨ τ=σ := by
  classical
  by_cases h : ∀ i, τ i=i
  · exact Or.inl (Equiv.ext h)
  push Not at h
  obtain ⟨i,hi⟩ := h
  have hti : τ i=σ i := (hchoice i).resolve_left hi
  have hsi : σ i≠i := by intro h; exact hi (hti.trans h)
  have hprop (k : ℕ) : τ ((σ^k) i) = σ ((σ^k) i) ∧ σ ((σ^k) i)≠(σ^k) i := by
    induction k with
    | zero => simpa using And.intro hti hsi
    | succ k ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      let x := (σ^k) i
      change τ (σ x)=σ (σ x) ∧ σ (σ x)≠σ x
      have hnx : τ (σ x) ≠ σ x := by
        intro hx
        exact ih.2 ((τ.injective (hx.trans ih.1.symm)))
      exact ⟨(hchoice (σ x)).resolve_left hnx, σ.injective.ne ih.2⟩
  refine Or.inr (Equiv.ext fun j => ?_)
  obtain ⟨k,rfl⟩ := ho i j
  exact (hprop k).1

omit [Fintype I] in
theorem binH_entry (σ : Equiv.Perm I) (u : I → F) (e : I → ℕ) (i j : I) :
    binH σ u e i j =
      (if i=j then 1 else 0) + (if σ j=i then C (u j)*X^(e j) else 0) := by
  simp [binH,Matrix.one_apply]

theorem binH_id_det (u : I → F) (e : I → ℕ) :
    (binH 1 u e).det = ∏ i, (1+C (u i)*X^(e i)) := by
  have hd : binH 1 u e = Matrix.diagonal (fun i => 1+C (u i)*X^(e i)) := by
    ext i j
    by_cases hij : i=j
    · subst i
      simp [binH_entry]
    · simp [binH_entry,hij,Ne.symm hij,Matrix.diagonal_apply_ne]
  rw [hd,Matrix.det_diagonal]

/-- A single nontrivial whole orbit has exactly two supported permutations:
identity and the cycle itself. -/
theorem binH_single_cycle_det [Nonempty I] (σ : Equiv.Perm I)
    (ho : OrbitAll σ) (hfix : ∀ i, σ i≠i) (u : I → F) (e : I → ℕ) :
    (binH σ u e).det =
      1 + Equiv.Perm.sign σ • (C (∏ i,u i)*X^(∑ i,e i)) := by
  classical
  have hσ : σ≠1 := by
    intro h
    obtain ⟨i⟩ := ‹Nonempty I›
    exact hfix i (congrFun (congrArg (fun p : Equiv.Perm I => (p : I → I)) h) i)
  let T (τ : Equiv.Perm I) := Equiv.Perm.sign τ • ∏ i, binH σ u e (τ i) i
  have hz (τ : Equiv.Perm I) (hτ : τ∉({1,σ}:Finset (Equiv.Perm I))) : T τ = 0 := by
    have hn : ¬∀ i, τ i=i ∨ τ i=σ i := by
      intro hh
      rcases orbit_all_choices ho hh with rfl|rfl <;> simp at hτ
    push Not at hn
    obtain ⟨i,hi,hj⟩ := hn
    have hp : (∏ i, binH σ u e (τ i) i)=0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [binH_entry,hi,Ne.symm hj])
    simp [T,hp]
  rw [Matrix.det_apply]
  change (∑ τ,T τ)=_
  have hsum : (∑ τ ∈ ({1,σ} : Finset (Equiv.Perm I)), T τ) = ∑ τ,T τ :=
    Finset.sum_subset (Finset.subset_univ _) (fun τ _ hτ => hz τ hτ)
  rw [← hsum, Finset.sum_pair hσ.symm]
  have h1 : T 1 = 1 := by simp [T,binH_entry,hfix]
  have hs : T σ = Equiv.Perm.sign σ • (C (∏ i,u i)*X^(∑ i,e i)) := by
    unfold T
    congr 1
    simp only [binH_entry,hfix,if_false,if_true,zero_add,
      Finset.prod_mul_distrib, ← map_prod C, Finset.prod_pow_eq_pow_sum]
  rw [h1,hs]

#print axioms orbit_all_choices
#print axioms binH_id_det
#print axioms binH_single_cycle_det
end
end RectangularH3.FirstAxes.SixOne
