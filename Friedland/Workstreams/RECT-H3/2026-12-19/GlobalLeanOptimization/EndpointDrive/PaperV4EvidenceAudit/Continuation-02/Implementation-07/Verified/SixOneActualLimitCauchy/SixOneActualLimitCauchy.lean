import SixOneActualLimitPhysical
namespace RectangularH3.FirstAxes.SixOne
open SixOneLiteralOwner Matrix
open scoped BigOperators Matrix
noncomputable section
variable {A B C D : Type*} {L K : A → Type*} {J : D → Type*}

theorem limitMiddle_eq_original_d1
    [∀ d,Fintype (J d)] {I H : Type*} [Fintype H]
    (Q : (g : A) → (B → ℂ) →ₗ[ℂ] (K g → ℂ))
    (y : Sigma L → B → ℂ) (owner : D → Sigma L) (nb : (d : D) → J d → Sigma L)
    (shift : Sigma L → ℂ) (vel : Sigma L → A → ℂ) (same : Sigma J → Bool)
    (w : (d : D) → J d → ℂ) (g : A) (evalLabel : I → D)
    (axis : I ⊕ I → K g) (lab : H → Sigma L) (selected : I → H)
    (eJ : (i : I) → Option (J (evalLabel i)) ≃ H)
    (hw : H → ℂ) (scale : I → ℂ)
    (howner : ∀ i, owner (evalLabel i) = lab (selected i))
    (hskip : ∀ i, eJ i none = selected i)
    (hnb : ∀ i j, nb (evalLabel i) j = lab (eJ i (some j)))
    (hweights : ∀ i j, (if same ⟨evalLabel i,j⟩ then w (evalLabel i) j else 0) =
      scale i * hw (eJ i (some j))) (i : I) (a : I ⊕ I) :
    limitMiddle Q y owner nb shift vel same w (evalLabel i) g (axis a) =
      scale i * (d1ClusterMinor selected
        (fun i h => hw h / (shift (lab h) - shift (lab (selected i))))
        (fun h => vel (lab h) g) (fun h c => Q g (y (lab h)) (axis c))
        (Sum.inr i) a) := by
  unfold limitMiddle d1ClusterMinor
  change _ = scale i * (∑ h, (hw h / (shift (lab h) - shift (lab (selected i)))) *
    (vel (lab h) g - vel (lab (selected i)) g) * Q g (y (lab h)) (axis a))
  rw [← (eJ i).sum_comp, Fintype.sum_option]
  simp only [hskip,sub_self,div_zero,zero_mul,zero_add]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [howner i,hnb i j]
  have he := hweights i j
  by_cases h : same ⟨evalLabel i,j⟩ = true
  · simp only [h,if_true] at he ⊢
    rw [he]
    ring
  · simp only [h,Bool.false_eq_true,if_false,mul_zero,zero_mul] at he ⊢
    calc
      0 = (scale i * hw (eJ i (some j))) *
        ((shift (lab (eJ i (some j))) - shift (lab (selected i)))⁻¹ *
          (vel (lab (eJ i (some j))) g - vel (lab (selected i)) g) *
            Q g (y (lab (eJ i (some j)))) (axis a)) := by rw [← he,zero_mul]
      _ = _ := by rw [div_eq_mul_inv]; ring
end
end RectangularH3.FirstAxes.SixOne
