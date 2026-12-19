import SmallWideCoreTangent152
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace RectangularH3.FortyEight.SmallWide
open scoped BigOperators
noncomputable section
variable {G : Type*} [Fintype G] [DecidableEq G]
variable {n q R : G → ℕ} {p : ℕ}

theorem core_velocity_lift152 (D : Blocks149 n q R p)
    (hRad : LinearIndependent ℂ (literalRadial149 D))
    (u : Label149 R → Fin p → ℂ) (v : Label149 R → Col149 n → ℂ) :
    ∃ Q, coreVelocity152 D u v Q := by
  classical
  let V : (Label149 R → ℂ) →ₗ[ℂ] GlobalPair149 n p :=
    Fintype.linearCombination ℂ (literalRadial149 D)
  have hV : Function.Injective V := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro w hw
    funext l
    exact Fintype.linearIndependent_iff.mp hRad w hw l
  obtain ⟨W,hW⟩ := V.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hV)
  let H (l : Label149 R) (d : Out149 q) :=
    -((∑ i, u l i * (∑ j, D.globalY l j * D.globalF i j d)) +
      (∑ j, v l j * (∑ i, D.x l i * D.globalF i j d)))
  let C : (Label149 R → ℂ) →ₗ[ℂ] (Out149 q → ℂ) :=
    Fintype.linearCombination ℂ H
  let Q := C.comp W
  let e (i : Fin p) (j : Col149 n) : GlobalPair149 n p :=
    Pi.single i (Pi.single j 1)
  refine ⟨fun i j d => Q (e i j) d, ?_⟩
  intro l d
  have he (x : GlobalPair149 n p) : (∑ i, ∑ j, x i j • e i j) = x := by
    funext i j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [e]
      · intro j' _ hj'
        simp [e,Pi.single_eq_of_ne (Ne.symm hj')]
      · simp
    · intro i' _ hi'
      simp [e,Pi.single_eq_of_ne (Ne.symm hi')]
    · simp
  have hp (l : Label149 R) : V (Pi.single l 1) = literalRadial149 D l := by
    simp [V, Fintype.linearCombination_apply_single]
  have hq : Q (literalRadial149 D l) = H l := by
    rw [← hp]
    change C ((W.comp V) (Pi.single l 1)) = H l
    simp [hW, C, Fintype.linearCombination_apply_single]
  have hsum := congrFun (congrArg Q (he (literalRadial149 D l))) d
  simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hq] using hsum

#print axioms core_velocity_lift152
end
end RectangularH3.FortyEight.SmallWide
