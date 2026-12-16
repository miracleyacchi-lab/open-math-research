import FortyEightRankDrop
import FortyEightPostLimit

/-! Eliminate the second torus degeneration from the strict mixed
criterion. S in this file is arbitrary, not necessarily diagonal-stable. -/
namespace RectangularH3.FortyEight
open Module
variable {a b c r E : ℕ}

theorem graded_stable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (S : Submodule K (Fin b → V)) (d : Fin b → K) : Stable (graded S) d := by
  intro w hw
  apply Submodule.mem_pi.mpr
  exact fun j hj => Submodule.smul_mem _ _ (Submodule.mem_pi.mp hw j hj)

/-- The sole evaluation input is (8) on the actual graded cuts. The
incidence rank is imposed *before* taking a column splitting. -/
def GradedExit (a b E r : ℕ)
    (e : OwnerLabels (count a b E) ≃ Fin r) (x : Fin r × Fin a → ℂ) : Prop :=
  let P := parents (a := a) (b := b) (E := E) e x
  ∀ q₀ ≤ E/b, ∀ a₀ ≤ a, ∀ n H N ρ : ℕ, 0 < N → 0 < ρ →
  ∀ (outsideLabels : Fin N ↪ Fin r)
    (S : Submodule ℂ (Fin b → Fin a → ℂ)) (A : Matrix (Fin N) (Fin ρ) ℂ),
  finrank ℂ S = r + H →
  (∀ t : Fin r, (Pi.single (e.symm t).1 (fun i => x (t,i)) : Fin b → Fin a → ℂ) ∈ S) →
  UnitTight A →
  ∀ scale Kmax Budget : ℝ, 0 < scale → 0 ≤ Kmax → 0 < B (n+1) q₀ a₀ →
  OutsideEvaluation (fun i => (e.symm (outsideLabels i)).1)
    (fun i l => x (outsideLabels i,l)) (fun j => P j ⊓ splitCut (graded S) j)
    (cutSize P (splitCut (graded S))) Kmax (n+1) →
  (finrank ℂ (incidence S (fun i l => x (outsideLabels i,l)) A) : ℝ) ≤ Budget →
  ¬ PointTest n b q₀ a₀ H N ρ scale Kmax Budget

theorem post_to_graded {e : OwnerLabels (count a b E) ≃ Fin r} {x : Fin r × Fin a → ℂ}
    (h : PostLimit a b E r e x) : GradedExit a b E r e x := by
  intro q₀ hq a₀ ha n H N ρ hn hr t S A hdim hrad hu scale Kmax Budget
    hs hk hB heval hi
  let d : Fin b → ℂ := fun j => j.val
  have hd : Function.Injective d := by
    intro i j he
    exact Fin.ext (Nat.cast_injective (R := ℂ) he)
  have hs' := (graded_dimension S).trans hdim
  have hr' := fun i => graded_single S _ _ (hrad i)
  have hle := graded_incidence_le S (fun i l => x (t i,l)) A
  exact h q₀ hq a₀ ha n H N ρ hn hr t (graded S) A d hd (graded_stable S d)
    hs' hr' hu scale Kmax Budget hs hk hB heval ((Nat.cast_le.mpr hle).trans hi)

theorem strict_graded_exit (hs : Strict a b c) :
    ∃ e : OwnerLabels (count a b (deficit a b c)) ≃ Fin (expected a b c),
      Contact.Generic (fun x : Fin (expected a b c) × Fin a → ℂ =>
        LinearIndependent ℂ (fun t : Fin (expected a b c) => fun k : Fin a × Fin b =>
          x (t,k.1) * (if k.2 = (e.symm t).1 then 1 else 0)) ∧
        GradedExit a b (deficit a b c) (expected a b c) e x) := by
  obtain ⟨e,h⟩ := strict_post_limit hs
  exact ⟨e,h.mono fun _ hx => ⟨hx.1,post_to_graded hx.2⟩⟩

#print axioms graded_stable
#print axioms post_to_graded
#print axioms strict_graded_exit
end RectangularH3.FortyEight
