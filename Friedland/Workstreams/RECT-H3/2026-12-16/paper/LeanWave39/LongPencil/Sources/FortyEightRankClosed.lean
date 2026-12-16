import FortyEightCompactBalance
import FortyEightRowMinor

/-! Closedness of a rank upper bound on any finite family of
continuous vectors, directly via minors. The bound can be real. -/
namespace RectangularH3.FortyEight
open Matrix Module
variable {X I J : Type*} [TopologicalSpace X] [Fintype I] [Fintype J]

theorem rank_closed (f : X → J → I → ℂ)
    (h : ∀ j i, Continuous fun x => f x j i) (budget : ℝ) :
    IsClosed {x : X | (finrank ℂ (Submodule.span ℂ (Set.range (f x))) : ℝ) ≤ budget} := by
  let A : X → Matrix I J ℂ := fun x => Matrix.of fun i j => f x j i
  have he : {x : X | (finrank ℂ (Submodule.span ℂ (Set.range (f x))) : ℝ) ≤ budget} =
      {x : X | ∀ d : ℕ, budget < d → ∀ (t : Fin d ↪ I) (s : Fin d ↪ J),
        ((A x).submatrix t s).det = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hb d hd t s
      by_contra hn
      have hr := (minor_rank_iff (A x)).mpr ⟨t,s,hn⟩
      exact hd.not_ge ((Nat.cast_le.mpr hr).trans hb)
    · intro hz
      by_contra! hb
      obtain ⟨t,s,ht⟩ := (minor_rank_iff (A x)).mp le_rfl
      exact ht (hz _ hb t s)
  rw [he, Set.ofPred_forall]
  apply isClosed_iInter
  intro d
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro _
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro t
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro s
  apply isClosed_eq _ continuous_const
  simp only [Matrix.det_apply', Matrix.submatrix_apply]
  apply continuous_finsetSum
  intro σ _
  apply Continuous.const_mul
  apply continuous_finsetProd
  intro i _
  exact h _ _

#print axioms rank_closed
end RectangularH3.FortyEight
