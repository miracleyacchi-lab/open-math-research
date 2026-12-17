import SmallWideSharedMinors92

namespace RectangularH3.SmallWide
open Matrix
open scoped Matrix BigOperators
variable {K J V S H : Type*} [Field K] [Fintype J] [Fintype S]

noncomputable def sharedPoolRows92 (D : S → Type*) (third : S ↪ H)
    (M : ∀ s, Matrix (D s) V K) : (Σ s,D s) → (V × H → K) := by
  classical
  exact fun si kh => if third si.1 = kh.2 then M si.1 si.2 kh.1 else 0

/-- Deleted or reused middle slots are local to the selected receiver.
Physical third slots must be globally distinct. -/
theorem shared_pool_independent92 (D : S → Type*) [∀ s,Fintype (D s)]
    (third : S ↪ H) (slot : ∀ s, D s ↪ V) (M : ∀ s, Matrix (D s) V K)
    (hi : ∀ s, LinearIndependent K ((M s).submatrix id (slot s)).row) :
    LinearIndependent K (sharedPoolRows92 D third M) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro f h p
  have hf : (∑ k : D p.1, f ⟨p.1,k⟩ • ((M p.1).submatrix id (slot p.1)).row k) = 0 := by
    funext v
    have hv := congrFun h (slot p.1 v,third p.1)
    simp only [Fintype.sum_sigma,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      Pi.zero_apply,sharedPoolRows92] at hv ⊢
    rw [Finset.sum_eq_single p.1] at hv
    · simpa [Matrix.row] using hv
    · intro s _ hne
      have hs : third s ≠ third p.1 := fun he => hne (third.injective he)
      simp [hs]
    · simp
  exact Fintype.linearIndependent_iff.mp (hi p.1) (fun k => f ⟨p.1,k⟩) hf p.2

variable [Infinite K]

theorem shared_short_pool92 (D : S → Type*) [∀ s,Fintype (D s)]
    [∀ s,DecidableEq (D s)] (A : ∀ s, Matrix (D s) J K)
    (third : S ↪ H) (slot : ∀ s, D s ↪ V)
    (hA : ∀ s, LinearIndependent K (A s).row) :
    ∃ Y : Matrix J V K,
      LinearIndependent K (sharedPoolRows92 D third (fun s => A s * Y)) := by
  classical
  obtain ⟨Y,hY⟩ := shared_physical_minors92 D A slot hA
  refine ⟨Y, shared_pool_independent92 D third slot _ (fun s => ?_)⟩
  have he : (A s * Y).submatrix id (slot s) = A s * Y.submatrix id (slot s) := rfl
  rw [he]
  exact Matrix.linearIndependent_rows_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit (hY s)))

#print axioms shared_short_pool92
end RectangularH3.SmallWide
