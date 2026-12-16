import FortyEightActualExit

/-! Restrict the first-mark open to the box bounds q₀ and a₋. This
uses the *same* generic owner lists for every permitted box. -/
namespace RectangularH3.FortyEight
open Module
variable {K : Type*} [Field K] {a b n q a₀ q₀ : ℕ}

theorem Joint.box {f : Fin b → Fin q → Dual K (Fin a → K)} (h : Joint a f)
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

theorem box_product [Infinite K]
    (P C : Fin b → Submodule K (Dual K (Fin a → K)))
    (f : Fin b → Fin q → Dual K (Fin a → K))
    (hf : ∀ i j, f i j ∈ P i) (hg : Joint a f) (ha : a₀ ≤ a) (hq : q₀ ≤ q)
    (t : Fin (n+1) ↪ Fin b) :
    (B (n+1) q₀ a₀ : ℝ) - B n q₀ a₀ * ∑ i, cutSize P C (t i) ≤ cutRank P C t := by
  have h := cut_product_bound (fun i => P (t i)) (fun i => C (t i))
    (fun i j => f (t i) (Fin.castLEEmb hq j))
    (fun i j => hf _ _) (hg.box ha hq t)
  rw [sub_le_iff_le_add, mul_comm]
  unfold cutRank cutSize dimR
  exact_mod_cast Nat.sub_le_iff_le_add.mp h

#print axioms Joint.box
#print axioms box_product
end RectangularH3.FortyEight
