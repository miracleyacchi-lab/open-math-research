import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Basic

namespace RectangularH3.ElevenCore

/-- Successive states of the fixed original core8.py source generator,
seed 1. The width-one rows consume eight X entries and one Y entry. -/
def elevenCoreSeedState : ℕ → ℕ
  | 0 => 1
  | n+1 => (48271*elevenCoreSeedState n)%2147483647

def elevenWidthOneY (j : Fin 5) : ℕ :=
  if j.val=0 then 741 else if j.val=1 then 1000 else if j.val=2 then 263 else
    if j.val=3 then 78 else 802

theorem eleven_width_one_y_seed_readback :
    ∀ j : Fin 5, elevenWidthOneY j=elevenCoreSeedState (9*(j.val+1))%1009 := by
  decide

private theorem eleven_width_one_y_pos : ∀ j : Fin 5, 0<elevenWidthOneY j := by
  decide

/-- The (1,3) diagonal test of ELEVEN §1, with all five actual
source/target products from seed 1. In width one, the diagonal
singularity row Zⱼ·yⱼ=0 is already a full rank test. -/
theorem eleven_core_diag_1_3_literal
    (Z : Fin 5 → Fin 8 → ℂ)
    (h : ∀ j u, Z j u * (elevenWidthOneY j:ℂ)=0) : Z=0 := by
  funext j u
  exact (mul_eq_zero.mp (h j u)).resolve_right (Nat.cast_ne_zero.mpr
    (Nat.ne_of_gt (eleven_width_one_y_pos j)))

/-- The (1,4) diagonal uses the first four rows of that same literal
seed; no off-diagonal singularity is posited. -/
theorem eleven_core_diag_1_4_literal
    (Z : Fin 4 → Fin 8 → ℂ)
    (h : ∀ j u, Z j u * (elevenWidthOneY (Fin.castLE (by decide) j):ℂ)=0) : Z=0 := by
  funext j u
  exact (mul_eq_zero.mp (h j u)).resolve_right (Nat.cast_ne_zero.mpr
    (Nat.ne_of_gt (eleven_width_one_y_pos (Fin.castLE (by decide) j))))

#print axioms eleven_width_one_y_seed_readback
#print axioms eleven_core_diag_1_3_literal
#print axioms eleven_core_diag_1_4_literal
end RectangularH3.ElevenCore
