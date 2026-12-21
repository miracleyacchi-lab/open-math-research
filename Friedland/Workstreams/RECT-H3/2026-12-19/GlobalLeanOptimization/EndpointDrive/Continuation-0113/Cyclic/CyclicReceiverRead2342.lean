import CyclicReceiverGlue2342

namespace RectangularH3.G29OneTarget
open MvPolynomial Matrix
open scoped BigOperators TensorProduct

universe u v
theorem native_project_embed2342 {a b c : ℕ} {YQ : Fin a → Type u} {ZQ : Fin a → Type v}
    [∀ i, AddCommGroup (YQ i)] [∀ i, Module ℂ (YQ i)]
    [∀ i, AddCommGroup (ZQ i)] [∀ i, Module ℂ (ZQ i)]
    (P : ∀ g, (Fin b → ℂ) →ₗ[ℂ] YQ g) (Q : ∀ g, (Fin c → ℂ) →ₗ[ℂ] ZQ g)
    (g : Fin a) (u : Fin b × Fin c → ℂ) :
    nativeReceiverProject2320 P Q (embedPhysicalRow2320 g u) =
      Pi.single g ((TensorProduct.map (P g) (Q g)) ((physicalPairCoordinates2320 b c).symm u)) := by
  funext h
  by_cases e : h = g
  · subst h
    have he : physicalRow2320 g (embedPhysicalRow2320 g u) = u := by
      funext j
      simp [physicalRow2320, embedPhysicalRow2320]
    change (TensorProduct.map (P g) (Q g)) ((physicalPairCoordinates2320 b c).symm
      (physicalRow2320 g (embedPhysicalRow2320 g u))) = _
    rw [he, Pi.single_eq_same]
  · have he : physicalRow2320 h (embedPhysicalRow2320 g u) = 0 := by
      funext j
      simp [physicalRow2320, embedPhysicalRow2320, e]
    change (TensorProduct.map (P h) (Q h)) ((physicalPairCoordinates2320 b c).symm
      (physicalRow2320 h (embedPhysicalRow2320 g u))) = _
    rw [he, map_zero, map_zero, Pi.single_eq_of_ne e]

variable {G : Type*} [DecidableEq G]

theorem cyclic_tail_one_row2342
    (A : ∀ i : Fin 25, Fin (M i.val) → G) (center : Fin 25 → G → ℂ)
    (speed : ∀ i : Fin 25, Fin (M i.val) → ℂ) (dest : Fin 25 → G → Fin 25)
    (t : RawYZ2320 → ℂ) (i : Fin 25) (u : Fin (M i.val)) (w : JIdx2320 i) :
    let f := fun q => eval (physicalSeed2342 t)
      (cyclicTailMatrix2342 A center speed (fun i G h => if dest i G = h then 1 else 0) i u w q)
    let g := dest i (A i u)
    f = embedPhysicalRow2320 g (physicalRow2320 g f) := by
  dsimp only
  funext q
  by_cases h : q.1 = dest i (A i u)
  · obtain ⟨g,l,k⟩ := q
    change g = dest i (A i u) at h
    subst g
    simp [embedPhysicalRow2320, physicalRow2320]
  · rw [cyclic_tail_zero2342]
    simp [embedPhysicalRow2320, h, Ne.symm h]

#print axioms native_project_embed2342
#print axioms cyclic_tail_one_row2342
end RectangularH3.G29OneTarget
