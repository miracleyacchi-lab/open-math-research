import Packed5Sound
import Packed5WideCore

namespace RectangularH3.Packed5
theorem mul_of_wide {A B W C T : Tree} {m k n : Nat}
    (hk : k*49 < 8192)
    (hW : ∀ i : Fin k, W.at i = pack 8192 n (entry B i))
    (h : ∀ i : Fin m, checkWideRow A W C T k n i = true) :
    matrix A m k * matrix B k n = matrix C m n := by
  ext i j
  rw [Matrix.mul_apply]
  change (∑ t : Fin k, (entry A i t : F) * (entry B t j : F)) = (entry C i j : F)
  rw [← dots_cast, ← ZMod.natCast_mod _ 5,
    checkedWide hk (fun t ht => hW ⟨t,ht⟩) (h i) j.isLt, ZMod.natCast_mod]

theorem matrix_delta {I : Tree} {n : Nat}
    (h : ∀ i j : Fin n, entry I i j = if i.val = j.val then 1 else 0) :
    matrix I n n = 1 := by
  ext i j
  rw [Matrix.one_apply]
  change (entry I i j : F) = _
  rw [h i j]
  by_cases h' : i = j
  · subst j; simp
  · have he : i.val ≠ j.val := fun hh => h' (Fin.ext hh)
    simp [h',he]

theorem matrix_zero (m n : Nat) : matrix (.leaf 0) m n = 0 := by
  ext i j
  simp [matrix,entry,Tree.at]

#print axioms mul_of_wide
end RectangularH3.Packed5
