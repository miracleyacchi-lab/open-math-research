import FortyEightLocalSample136
import CorrelatedEvaluationArchive133

namespace RectangularH3.FortyEight
open Module Submodule Set
noncomputable section
variable {a b n q a₀ q₀ : ℕ}

private theorem joint_box136 {f : Fin b → Fin q → Dual ℂ (Fin a → ℂ)} (h : Joint a f)
    (ha : a₀ ≤ a) (hq : q₀ ≤ q) (t : Fin n ↪ Fin b) :
    Joint a₀ (fun i j => f (t i) (Fin.castLEEmb hq j)) := by
  intro S hs
  let g := t.prodMap (Fin.castLEEmb hq)
  let U := S.image g
  have hI := h U (Finset.card_image_le.trans (hs.trans ha))
  let e : S → U := fun s => ⟨g s.val,Finset.mem_image_of_mem _ s.property⟩
  have he : Function.Injective e := by
    intro x y hxy
    exact Subtype.ext (g.injective (congrArg Subtype.val hxy))
  unfold LinearIndepOn at hI
  exact hI.comp e he

theorem owner_product_of_joint136
    (m : Fin b → ℕ)
    (P C : Fin b → Submodule ℂ (Dual ℂ (Fin a → ℂ)))
    (hP : ∀ i, finrank ℂ (P i) = a - m i)
    (hC : ∀ i, C i ≤ P i)
    (f : Fin b → Fin q → Dual ℂ (Fin a → ℂ))
    (hf : ∀ i j, f i j ∈ P i) (hg : Joint a f) (ha : a₀ ≤ a) (hq : q₀ ≤ q)
    (t : OrderedOwners133 (n+1) b) :
    (lowChoices132 (n+1) q₀ a₀).card ≤ finrank ℂ (productSpace (fun i => C (t i))) +
      (lowChoices132 n q₀ a₀).card * ∑ i, (a - m (t i) - finrank ℂ (C (t i))) := by
  have h := cut_product_bound (fun i => P (t i)) (fun i => C (t i))
    (fun i j => f (t i) (Fin.castLEEmb hq j))
    (fun i j => hf _ _) (joint_box136 hg ha hq t)
  have he (i : Fin (n+1)) : P (t i) ⊓ C (t i) = C (t i) :=
    inf_eq_right.mpr (hC _)
  change B (n+1) q₀ a₀ - (∑ i : Fin (n+1), (finrank ℂ (P (t i)) -
    finrank ℂ (P (t i) ⊓ C (t i) : Submodule ℂ _))) * B n q₀ a₀ ≤
      finrank ℂ (productSpace (fun i => P (t i) ⊓ C (t i))) at h
  have hsum : (∑ i : Fin (n+1), (finrank ℂ (P (t i)) -
      finrank ℂ (P (t i) ⊓ C (t i) : Submodule ℂ _))) =
        ∑ i, (a - m (t i) - finrank ℂ (C (t i))) := by
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg₂ Nat.sub (hP (t i)) (congrArg (fun U : Submodule ℂ _ => finrank ℂ U) (he i))
  have hforms : (fun i : Fin (n+1) => P (t i) ⊓ C (t i)) = (fun i => C (t i)) := funext he
  rw [hsum, hforms] at h
  have hh := Nat.sub_le_iff_le_add.mp h
  simpa only [B, words, lowChoices132, Nat.mul_comm] using hh

#print axioms owner_product_of_joint136
end
end RectangularH3.FortyEight
