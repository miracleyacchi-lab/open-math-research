import MixedPencilGrid

/-! The least feasible core is read from a closed formula. -/
namespace RectangularH3.Packing
open scoped Nat

def minCore (a w : ℕ) : ℕ :=
  let u := max 3 (w+2-a)
  if u = a then u+1 else u

theorem minCore_spec (a w : ℕ) :
    3 ≤ minCore a w ∧ minCore a w ≠ a ∧ w ≤ a+minCore a w-2 ∧
      ∀ u, 3 ≤ u → u ≠ a → w ≤ a+u-2 → minCore a w ≤ u := by
  let m := max 3 (w+2-a)
  have hm3 : 3≤m := le_max_left _ _
  have hmw : w+2-a≤m := le_max_right _ _
  have hmin (u : ℕ) (hu : 3≤u) (hw : w≤a+u-2) : m≤u :=
    max_le hu (by omega)
  change 3 ≤ (if m=a then m+1 else m) ∧ (if m=a then m+1 else m) ≠ a ∧
    w ≤ a+(if m=a then m+1 else m)-2 ∧
    ∀ u, 3 ≤ u → u ≠ a → w ≤ a+u-2 → (if m=a then m+1 else m) ≤ u
  by_cases he : m=a
  · simp only [if_pos he]
    refine ⟨by omega,by omega,by omega,?_⟩
    intro u hu hne hw
    have := hmin u hu hw
    omega
  · simp only [if_neg he]
    exact ⟨hm3,he,by omega,fun u hu _ hw => hmin u hu hw⟩

def MixedPencilCheck (a b c : ℕ) : Prop :=
  let r := expected a b c
  let d := deficit a b c-L a b
  let w := c ⌈/⌉ (r-c)
  2 ≤ d ∧ c < r ∧ minCore a w+(d-1)*w ≤ b

instance (a b c : ℕ) : Decidable (MixedPencilCheck a b c) := by
  unfold MixedPencilCheck
  infer_instance

theorem mixedPencilCheck_iff {a b c : ℕ} :
    MixedPencilCheck a b c ↔ MixedPencilGate a b c := by
  unfold MixedPencilCheck MixedPencilGate
  let w := c ⌈/⌉ (expected a b c-c)
  constructor
  · rintro ⟨hd,hc,hh⟩
    obtain ⟨h₁,h₂,h₃,_⟩ := minCore_spec a w
    exact ⟨hd,hc,minCore a w,h₁,h₂,h₃,hh⟩
  · rintro ⟨hd,hc,u,h₁,h₂,h₃,hh⟩
    have hu := (minCore_spec a w).2.2.2 u h₁ h₂ h₃
    exact ⟨hd,hc,(Nat.add_le_add_right hu _).trans hh⟩

theorem grid_of_mixed_pencil_check {a b c : ℕ} (hs : Strict a b c)
    (hg : MixedPencilCheck a b c) : GridSpan a b c (expected a b c) :=
  grid_of_mixed_pencil_gate hs (mixedPencilCheck_iff.mp hg)

/-- Representative nondivisible example outside the old equal-width
pencil gate. The scalar test is computed; the rank follows symbolically. -/
theorem mixed_example : GridSpan 7 101 576 (expected 7 101 576) := by
  apply grid_of_mixed_pencil_check
  · constructor <;> decide +kernel
  · decide +kernel

#print axioms mixedPencilCheck_iff
#print axioms grid_of_mixed_pencil_check
#print axioms mixed_example
end RectangularH3.Packing
