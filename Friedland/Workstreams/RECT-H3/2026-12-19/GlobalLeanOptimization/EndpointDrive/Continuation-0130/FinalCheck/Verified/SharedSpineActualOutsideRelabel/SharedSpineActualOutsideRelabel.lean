import SharedSpineActualOutsideVandermonde
import SharedSpineActualMaximalMark
import Mathlib.Logic.Equiv.Fintype

namespace RectangularH3.SharedSpine.Literal
open Matrix

/-- Moving a witness to the prescribed outside label roster leaves the
literal normal equations and both ambient maximum conditions unchanged. -/
theorem actual_normal_relabel_rank_kernel
    {a b c r : ℕ} (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (z : Fin r → Fin c → ℂ) (N : RawIndex a b c → ℂ) (σ : Equiv.Perm (Fin r)) :
    (originalNormalMatrix (x ∘ σ) (y ∘ σ) (z ∘ σ)).rank =
        (originalNormalMatrix x y z).rank ∧
      (originalNormalMatrix (x ∘ σ) (y ∘ σ) (z ∘ σ) *ᵥ N = 0 ↔
        originalNormalMatrix x y z *ᵥ N = 0) := by
  let e : RawArm a b c r ≃ RawArm a b c r := σ.prodCongr (Equiv.refl _)
  let A := originalNormalMatrix x y z
  have h : originalNormalMatrix (x ∘ σ) (y ∘ σ) (z ∘ σ) =
      A.submatrix e (Equiv.refl _) := by
    ext ⟨l,arm⟩ ⟨i,j,k⟩
    rcases arm with ia | ib | ic <;> rfl
  constructor
  · rw [h, A.rank_submatrix e (Equiv.refl _)]
  · rw [h, Matrix.submatrix_mulVec_equiv A N e (Equiv.refl _)]
    change ((A *ᵥ N) ∘ e = 0 ↔ A *ᵥ N = 0)
    constructor
    · intro hh
      funext j
      obtain ⟨l,rfl⟩ := e.surjective j
      exact congrFun hh l
    · intro hh
      rw [hh]
      rfl

/-- Preserve the distinguished outside label as well as the ordered basis
labels when moving the literal nonzero minor to prescribed positions. -/
theorem actual_outside_relabel_selected
    {w r : ℕ} (i : Fin r) (p q : Fin w ↪ Fin r)
    (hp : ∀ j, p j ≠ i) (hq : ∀ j, q j ≠ i) :
    ∃ σ : Equiv.Perm (Fin r), σ i = i ∧ ∀ j, σ (p j) = q j := by
  let f : Option (Fin w) → Fin r := fun v => v.elim i p
  let g : Option (Fin w) → Fin r := fun v => v.elim i q
  have hf : Function.Injective f := by
    intro a b h
    cases a <;> cases b
    · rfl
    · exact (hp _ h.symm).elim
    · exact (hp _ h).elim
    · exact congrArg some (p.injective h)
  have hg : Function.Injective g := by
    intro a b h
    cases a <;> cases b
    · rfl
    · exact (hq _ h.symm).elim
    · exact (hq _ h).elim
    · exact congrArg some (q.injective h)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  exact ⟨σ,hσ none,fun j => hσ (some j)⟩

#print axioms actual_normal_relabel_rank_kernel
#print axioms actual_outside_relabel_selected
end RectangularH3.SharedSpine.Literal
