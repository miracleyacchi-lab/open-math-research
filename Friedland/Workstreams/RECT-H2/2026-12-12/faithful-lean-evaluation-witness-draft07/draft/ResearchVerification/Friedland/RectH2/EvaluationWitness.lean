import ResearchVerification.Friedland.RectH2.FiniteDeformation

/-! Canonical paper 2c864453 §2.1. The explicit columns
s² e_i + e_(i+1) witness simultaneous finite-point and leading rank.
Only the witness and stack/annihilator identification are implemented
here; the openness of the projective incidence condition is separate. -/
namespace ResearchVerification.Friedland.RectH2.EvaluationWitness

open Matrix
open scoped BigOperators

def leading (N d : ℕ) : Matrix (Fin N) (Fin d) ℂ :=
  fun i j => if i.val = j.val then 1 else 0

def constant (N d : ℕ) : Matrix (Fin N) (Fin d) ℂ :=
  fun i j => if i.val = j.val + 1 then 1 else 0

def witness (N d : ℕ) (s : ℂ) : Matrix (Fin N) (Fin d) ℂ :=
  fun i j => constant N d i j + s^2 * leading N d i j

theorem leading_injective (N d : ℕ) (hd : d ≤ N) :
    Function.Injective (leading N d).mulVec := by
  classical
  apply FiniteDeformation.injective_of_zero
  intro v hv
  funext j
  let i : Fin N := ⟨j.val, by have := j.isLt; omega⟩
  have h := congrFun hv i
  change (∑ k : Fin d, leading N d i k * v k) = 0 at h
  rw [Finset.sum_eq_single j] at h
  · simpa [leading,i] using h
  · intro k _ hk
    have hn : i.val ≠ k.val := by
      intro he
      apply hk
      apply Fin.ext
      exact he.symm
    simp [leading,hn]
  · simp

/-- Row immediately after column j contains the constant contribution
v_j. All leading contributions are from later columns. -/
theorem witness_row_of_later_zero (N d : ℕ) (hd : d < N) (s : ℂ)
    (v : Fin d → ℂ) (j : Fin d)
    (hlater : ∀ k : Fin d, j.val < k.val → v k = 0) :
    (witness N d s).mulVec v ⟨j.val+1,by have := j.isLt; omega⟩ = v j := by
  classical
  let i : Fin N := ⟨j.val+1,by have := j.isLt; omega⟩
  change (∑ k : Fin d, witness N d s i k * v k) = v j
  rw [Finset.sum_eq_single j]
  · have hn : i.val ≠ j.val := by dsimp [i]; omega
    have he : i.val = j.val+1 := rfl
    simp [witness,constant,leading,he,hn]
  · intro k _ hk
    have hc : i.val ≠ k.val+1 := by
      intro he
      apply hk
      apply Fin.ext
      dsimp [i] at he
      omega
    by_cases he : i.val = k.val
    · have hlt : j.val < k.val := by dsimp [i] at he; omega
      rw [hlater k hlt,mul_zero]
    · simp [witness,constant,leading,hc,he]
  · simp

/-- Descending induction, valid even at s=0. This is the exact witness
in the original proof, not a substitute generic matrix. -/
theorem witness_injective (N d : ℕ) (hd : d < N) (s : ℂ) :
    Function.Injective (witness N d s).mulVec := by
  classical
  apply FiniteDeformation.injective_of_zero
  intro v hv
  have aux : ∀ n : ℕ, ∀ j : Fin d, d-j.val=n → v j=0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro j hj
      have hlater : ∀ k : Fin d, j.val < k.val → v k=0 := by
        intro k hk
        have hlt : d-k.val<n := by
          have := j.isLt
          have := k.isLt
          omega
        exact ih (d-k.val) hlt k rfl
      let i : Fin N := ⟨j.val+1,by have := j.isLt; omega⟩
      have hrow := witness_row_of_later_zero N d hd s v j hlater
      exact hrow.symm.trans (congrFun hv i)
  funext j
  exact aux (d-j.val) j rfl

theorem simultaneous_witness (N d : ℕ) (hd : d < N) :
    Function.Injective (leading N d).mulVec ∧
      ∀ s : ℂ, Function.Injective (witness N d s).mulVec :=
  ⟨leading_injective N d (Nat.le_of_lt hd),witness_injective N d hd⟩

section Stack
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Ordinary bilinear row pairing, not a Hermitian pairing. -/
def rowPair (v : I → ℂ) : (I → ℂ) →ₗ[ℂ] ℂ where
  toFun r := ∑ i : I, r i * v i
  map_add' r q := by
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' a r := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum,
      RingHom.id_apply]

/-- Selecting spanning rows does not change the annihilator.
This is the step from the finite-exclusion span to the actual stack
kernel in §2.1; it does not assert the span exists. -/
theorem stack_kernel_iff (W : Submodule ℂ (I → ℂ))
    (M : Matrix J I ℂ)
    (hspan : Submodule.span ℂ (Set.range fun j : J => M j) = W)
    (v : I → ℂ) :
    M.mulVec v = 0 ↔ ∀ r ∈ W, rowPair v r = 0 := by
  constructor
  · intro h r hr
    have hker : W ≤ LinearMap.ker (rowPair v) := by
      rw [← hspan]
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      apply LinearMap.mem_ker.mpr
      exact congrFun h j
    exact LinearMap.mem_ker.mp (hker hr)
  · intro h
    funext j
    have hr : M j ∈ W := by
      rw [← hspan]
      exact Submodule.subset_span ⟨j,rfl⟩
    exact h (M j) hr

/-- The actual row of [U, LU, L²U] in the three coefficient blocks. -/
def evaluationRow {N : Type*} (s : ℂ) (r : N → ℂ) :
    Fin 3 × N → ℂ :=
  fun q => s^q.1.val * r q.2

theorem evaluationRow_pair {N : Type*} [Fintype N] (s : ℂ)
    (r : N → ℂ) (v : Fin 3 × N → ℂ) :
    rowPair v (evaluationRow s r) =
      ∑ a : Fin 3, ∑ i : N, (s^a.val*r i)*v (a,i) := by
  change (∑ q : Fin 3 × N, (s^q.1.val*r q.2)*v q) = _
  rw [Fintype.sum_prod_type]

end Stack

#print axioms leading_injective
#print axioms witness_row_of_later_zero
#print axioms witness_injective
#print axioms simultaneous_witness
#print axioms stack_kernel_iff
#print axioms evaluationRow_pair
end ResearchVerification.Friedland.RectH2.EvaluationWitness

