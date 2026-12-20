import SixOneD1ClusterMinor
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

namespace RectangularH3.FirstAxes.SixOne
open Matrix
open scoped BigOperators Matrix

private theorem same_packet_linear_row {H : Type*} [Fintype H] [DecidableEq H]
    (u w Y : H → ℂ) (hu : Function.Injective u) (i : H) :
    (∑ j, (w j / (u j - u i)) * (u j - u i) * Y j) =
      (∑ j, w j * Y j) - w i * Y i := by
  calc
    _ = ∑ j, (if j=i then 0 else w j * Y j) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j=i
      · subst j; simp
      · have hn := sub_ne_zero.mpr (fun e => h (hu e))
        rw [div_mul_cancel₀ _ hn,if_neg h]
    _ = _ := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← Finset.sum_erase_add
        (f := fun j => w j * Y j) _ (Finset.mem_univ i)]
      simp only [if_true,add_sub_assoc,sub_self,add_zero]
      apply Finset.sum_congr rfl
      intro j hj
      exact if_neg (Finset.ne_of_mem_erase hj)

/-- One projected list works for *every* evaluation of the original even
packet. The ordinary vectors have first coordinate 1, and the common
weighted vector has first coordinate 0 and second coordinate w j₀. -/
theorem even_packet_common_literal_minors {H : Type*} [Fintype H] [DecidableEq H]
    (u w : H → ℂ) (hu : Function.Injective u) (hsum : ∑ j,w j = 0)
    (j₀ : H) :
    ∃ Y : H → Unit ⊕ Unit → ℂ, ∀ i : H,
      (d1ClusterMinor (fun _ : Unit => i)
        (fun _ j => w j / (u j - u i)) u Y).det = w j₀ := by
  let t : H → ℂ := fun j => if j=j₀ then 1 else 0
  let Y : H → Unit ⊕ Unit → ℂ := fun j col => col.elim (fun _ => 1) (fun _ => t j)
  refine ⟨Y,fun i => ?_⟩
  let A : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ :=
    Matrix.of fun r c => r.elim (fun _ => c.elim (fun _ => 1) (fun _ => t i))
      (fun _ => c.elim (fun _ => -w i) (fun _ => w j₀-w i*t i))
  have ht : ∑ j,w j * t j = w j₀ := by
    rw [Finset.sum_eq_single j₀]
    · simp [t]
    · intro j _ hj; simp [t,hj]
    · simp
  have hA : d1ClusterMinor (fun _ : Unit => i)
      (fun _ j => w j / (u j - u i)) u Y = A := by
    ext r c
    rcases r with ⟨⟩|⟨⟩ <;> rcases c with ⟨⟩|⟨⟩
    · rfl
    · rfl
    · change (∑ j, (w j / (u j-u i)) * (u j-u i) * (1:ℂ)) = -w i
      rw [same_packet_linear_row u w _ hu i]
      simp [hsum]
    · change (∑ j, (w j / (u j-u i)) * (u j-u i) * t j) = w j₀-w i*t i
      rw [same_packet_linear_row u w _ hu i,ht]
  rw [hA]
  let e' : Fin 2 ≃ Unit ⊕ Unit :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (finOneEquiv) (finOneEquiv))
  have hdet : (A.submatrix e' e').det = A.det := Matrix.det_submatrix_equiv_self e' A
  rw [← hdet,Matrix.det_fin_two]
  change 1*(w j₀-w i*t i) - t i*(-w i) = w j₀
  ring

end RectangularH3.FirstAxes.SixOne
