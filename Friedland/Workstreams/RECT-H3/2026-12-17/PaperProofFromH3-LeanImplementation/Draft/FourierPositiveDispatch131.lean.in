import FourierPlanBatches131
import FourierMainLocal131

/-! Extended-width geometry is fed to the actual support partition.
Until the short local theorem is connected, its only remaining premise
is stated exactly as a literal full-column witness on short batches. -/
namespace RectangularH3.FortyEight.Mixed.FourierAllocation129
open RectangularH3.FortyEight.Mixed.Fourier129
open RectangularH3.FortyEight.Fourier.Main MvPolynomial
noncomputable section

variable {a b c : ℕ} (P : FourierAllocation129 a b c)

theorem main_positive_batch_of_plan131 (ha : 10 ≤ a) (hab : a ≤ b) (i : Fin P.n)
    (hrem : 0 < P.rem131 i) (hwide : 2*(deficit a b c/b)+3 ≤ a) :
    ∃ pivot : Fin (expected a b c) → Fin b, ∃ z : Raw (expected a b c) a b c,
      Function.Injective ((literalBatchV P.owner131 P.slice131 i pivot).map
        (eval (supported P.owner131 P.slice131 z))).mulVec := by
  have hr : expected a b c ≤ a*b := by
    rw [←fourier_rank_expected129 ha hab]
    exact Nat.sub_le _ _
  have hbudget := P.cap_budget i
  rw [P.cap_split131 i] at hbudget
  have hlo := P.cap_lt i
  rw [P.cap_split131 i] at hlo
  have huse :
      Fintype.card (Labels P.owner131 i) ≤ (deficit a b c/b)*P.width i+P.rem131 i := by
    rw [←Fintype.card_congr (P.labelsAt131 i),Fintype.card_fin,←P.cap_split131 i]
    exact P.fits i
  obtain ⟨pivot,z,hz,_⟩ := main_nonintegral_local_witness131 (P.slots131 i)
    (P.width_pos i) (P.width_le i) P.qpos hrem (P.rem_lt131 i)
    hwide hr hlo.le hbudget huse
  exact ⟨pivot,z,hz⟩

theorem code_open_of_short_batches131 (ha : 10 ≤ a) (hab : a ≤ b)
    (hshort : ∀ i, 0 < P.rem131 i → ¬ (2*(deficit a b c/b)+3 ≤ a) →
      P.width i < b → (deficit a b c/b)*P.width i ≤ b →
      deficit a b c/b+3 ≤ a →
      ∃ pivot : Fin (expected a b c) → Fin b, ∃ z : Raw (expected a b c) a b c,
        Function.Injective ((literalBatchV P.owner131 P.slice131 i pivot).map
          (eval (supported P.owner131 P.slice131 z))).mulVec) :
    Contact.Generic (fun z : Raw (expected a b c) a b c => Function.Injective (codedSecond z)) := by
  apply P.code_open_of_positive_batches131 ha hab
  intro i hi
  by_cases hw : 2*(deficit a b c/b)+3 ≤ a
  · exact P.main_positive_batch_of_plan131 ha hab i hi hw
  · have ho := P.legal i
    change 2*(deficit a b c/b)+3 ≤ a ∨
      (P.width i < b ∧ (deficit a b c/b)*P.width i ≤ b ∧ deficit a b c/b+3 ≤ a) at ho
    obtain ⟨hb,hroom,ha'⟩ := ho.resolve_left hw
    exact hshort i hi hw hb hroom ha'

#print axioms main_positive_batch_of_plan131
#print axioms code_open_of_short_batches131
end
end RectangularH3.FortyEight.Mixed.FourierAllocation129
