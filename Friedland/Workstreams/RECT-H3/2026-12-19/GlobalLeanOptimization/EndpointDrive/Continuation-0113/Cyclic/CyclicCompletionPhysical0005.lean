import CyclicLocalCompletion0005
import CyclicReceiverRead2342
import CyclicSeedSpans2342

namespace RectangularH3.G29OneTarget
open MvPolynomial Matrix LinearMap

variable {G : Type*} [DecidableEq G]
variable (A : ∀ i : Fin 25, Fin (M i.val) → G)
variable (center : Fin 25 → G → ℂ) (speed : ∀ i : Fin 25, Fin (M i.val) → ℂ)
variable (dest : Fin 25 → G → Fin 25)

noncomputable def cyclicDestVector0005 (i : Fin 25) (k : G) (h : Fin 25) : ℂ :=
  if dest i k = h then 1 else 0

theorem cyclic_completion_col_mem0005 (g : Fin 25) (t : RawYZ2320 → ℂ)
    (p : CyclicCompletionLabel0005) :
    embedPhysicalRow2320 g (fun q => eval (physicalSeed2342 t)
      (cyclicCompletionRow0005 A center speed dest g q p)) ∈
      cyclicSeedRange2342 A center speed (cyclicDestVector0005 dest) t := by
  classical
  let B := (cyclicCommonMatrix2342 A center speed (cyclicDestVector0005 dest)).map
    (eval (physicalSeed2342 t))
  rcases p with p | ⟨i,u,w⟩
  · let j : CyclicColumn2342 := .inl (p,.inl g)
    have H := matrix_column_mem0005 B j
    have he : embedPhysicalRow2320 g (fun q => eval (physicalSeed2342 t)
        (cyclicCompletionRow0005 A center speed dest g q (.inl p))) = (fun q => B q j) := by
      funext q
      change (if q.1 = g then eval (physicalSeed2342 t)
        (cyclicCompletionRow0005 A center speed dest g q.2 (.inl p)) else 0) = _
      rw [cyclic_completion_first_entry0005]
      simp only [B, j, Matrix.map_apply, cyclicCommonMatrix2342, cyclic_base_eval2342,
        tangentMatrix, yi2342, zi2342, physicalSeed2342, Sum.elim_inl, eq_comm]
    rw [he]
    exact H
  · by_cases h : dest i (A i u) = g
    · subst g
      let j : CyclicColumn2342 := .inr (.inr ⟨i,u,w⟩)
      have H := matrix_column_mem0005 B j
      have he : (fun q => B q j) = embedPhysicalRow2320 (dest i (A i u))
          (fun q => eval (physicalSeed2342 t)
            (cyclicCompletionRow0005 A center speed dest (dest i (A i u)) q (.inr ⟨i,u,w⟩))) := by
        let f : TensorIndex 25 47 75 → ℂ := fun q => eval (physicalSeed2342 t)
          (cyclicTailMatrix2342 A center speed (cyclicDestVector0005 dest) i u w q)
        let g := dest i (A i u)
        have hf : f = embedPhysicalRow2320 g (physicalRow2320 g f) :=
          cyclic_tail_one_row2342 A center speed dest t i u w
        have hg : physicalRow2320 g f = (fun q => eval (physicalSeed2342 t)
            (cyclicCompletionRow0005 A center speed dest g q (.inr ⟨i,u,w⟩))) := by
          funext q
          simp only [physicalRow2320, LinearMap.coe_mk, AddHom.coe_mk, f, g,
            cyclicCompletionRow0005, Matrix.fromCols, Matrix.of_apply, Sum.elim_inr,
            cyclicTailRow0005, eq_self, if_true]
          rfl
        exact hf.trans (congrArg (embedPhysicalRow2320 g) hg)
      rw [← he]
      exact H
    · have H : (fun q => eval (physicalSeed2342 t)
            (cyclicCompletionRow0005 A center speed dest g q (.inr ⟨i,u,w⟩))) = 0 := by
        funext q
        simp [cyclicCompletionRow0005, cyclicTailRow0005, Matrix.fromCols,h]
      rw [H,map_zero]
      exact (cyclicSeedRange2342 A center speed (cyclicDestVector0005 dest) t).zero_mem

#print axioms cyclic_completion_col_mem0005
end RectangularH3.G29OneTarget
