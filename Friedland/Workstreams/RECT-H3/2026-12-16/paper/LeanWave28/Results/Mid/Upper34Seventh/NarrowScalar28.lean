import SplitFin26
import SplitLeaf26

/-! A scaled integer right inverse for genuine two-arm leaves.  Only
integer computations take place in the finite certificates. -/
namespace RectangularH3.Split26.Pure28

private theorem map_matrix {I J K R A B C : Type*}
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (p : Par I J K R A B C → ℤ) :
    (matrix p).map (Int.castRingHom ℂ) = matrix (Int.castRingHom ℂ ∘ p) := by
  ext r c
  rcases r with ⟨i,j,k⟩
  rcases c with ⟨t,u|d|w⟩|⟨t,u⟩|⟨t,d⟩|⟨t,w⟩ <;>
    simp only [Matrix.map_apply, matrix, x, y, z, Function.comp_apply] <;> split <;> simp

abbrev P (n x y : ℕ) := Par (Fin 3) (Fin n) (Fin n) (Fin 0) (Fin 0) (Fin x) (Fin y)
abbrev W (n : ℕ) := Row (Fin 3) (Fin n) (Fin n)
abbrev Q (n x y : ℕ) := Col (Fin 3) (Fin n) (Fin n) (Fin 0) (Fin 0) (Fin x) (Fin y)

theorem scaled {n x y : ℕ} (p : P n x y → ℤ) (r : Matrix (Q n x y) (W n) ℤ)
    (d : ℤ) (hd : d ≠ 0)
    (h : ∀ i j, (matrix p * r) i j = if i=j then d else 0) :
    NatRealized 3 n n 0 0 x y := by
  refine ⟨Int.castRingHom ℂ ∘ p, ?_⟩
  have he : matrix (Int.castRingHom ℂ ∘ p) * r.map (Int.castRingHom ℂ) =
      Matrix.diagonal (fun _ => (d:ℂ)) := by
    rw [←map_matrix,←Matrix.map_mul]
    ext i j
    rw [Matrix.map_apply,h]
    by_cases hij : i=j <;> simp [hij]
  have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd
  intro out
  refine ⟨(r.map (Int.castRingHom ℂ)).mulVec (fun i => out i / d), ?_⟩
  rw [Matrix.mulVec_mulVec, he]
  funext i
  rw [Matrix.mulVec_diagonal]
  exact mul_div_cancel₀ (out i) hd'

def rows (n : ℕ) : List (W n) :=
  (List.finRange 3).flatMap fun i => (List.finRange n).flatMap fun j =>
    (List.finRange n).map fun k => (i,j,k)

theorem mem_rows {n : ℕ} (w : W n) : w ∈ rows n := by
  obtain ⟨i,j,k⟩ := w
  simp [rows]

#print axioms scaled
end RectangularH3.Split26.Pure28
