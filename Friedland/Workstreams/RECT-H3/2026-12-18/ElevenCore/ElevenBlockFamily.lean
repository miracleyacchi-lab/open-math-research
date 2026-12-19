import ElevenCone
import ElevenGeometricWitness

namespace RectangularH3.ElevenCore
open scoped BigOperators

def adjacentBlockType (x y : ℕ) (q : Fin 4) :
    Fin x ⊕ Fin y → Fin 5 :=
  Sum.elim (fun _ => ⟨q.val, by omega⟩)
    (fun _ => ⟨q.val+1, by omega⟩)

theorem adjacentBlockType_sum (x y : ℕ) (q : Fin 4)
    (f : Fin 5 → ℕ) :
    ∑ s, f (adjacentBlockType x y q s) =
      x * f ⟨q.val, by omega⟩ + y * f ⟨q.val+1, by omega⟩ := by
  rw [Fintype.sum_sum_type]
  simp [adjacentBlockType, nsmul_eq_mul]

theorem eleven_block_family (B H : ℕ)
    (hl : 3*B ≤ H) (hu : H ≤ 4*B) :
    ∃ (x y : ℕ) (q : Fin 4),
      (∑ s, blockWidth (adjacentBlockType x y q s)) = B ∧
      (∑ s, blockHeight (adjacentBlockType x y q s)) = H ∧
      (∑ s, (8*blockWidth (adjacentBlockType x y q s) -
        blockHeight (adjacentBlockType x y q s))) = 8*B-H ∧
      (∀ s, (adjacentBlockType x y q s).val = q.val ∨
        (adjacentBlockType x y q s).val = q.val+1) := by
  have ht (x y : ℕ) (q : Fin 4) (s : Fin x ⊕ Fin y) :
      (adjacentBlockType x y q s).val = q.val ∨
      (adjacentBlockType x y q s).val = q.val+1 := by
    cases s <;> simp [adjacentBlockType]
  rcases RectangularH3.eleven_adjacent_blocks B H hl hu with
    ⟨x,y,hB,hH⟩ | ⟨x,y,hB,hH⟩ | ⟨x,y,hB,hH⟩ | ⟨x,y,hB,hH⟩
  · refine ⟨x,y,0,?_,?_,?_,ht x y 0⟩ <;>
      rw [adjacentBlockType_sum] <;>
      change _ at * <;> simp [blockWidth, blockHeight] at * <;> omega
  · refine ⟨x,y,1,?_,?_,?_,ht x y 1⟩ <;>
      rw [adjacentBlockType_sum] <;>
      simp [blockWidth, blockHeight] at * <;> omega
  · refine ⟨x,y,2,?_,?_,?_,ht x y 2⟩ <;>
      rw [adjacentBlockType_sum] <;>
      simp [blockWidth, blockHeight] at * <;> omega
  · refine ⟨x,y,3,?_,?_,?_,ht x y 3⟩ <;>
      rw [adjacentBlockType_sum] <;>
      simp [blockWidth, blockHeight] at * <;> omega

#print axioms eleven_block_family
end RectangularH3.ElevenCore
