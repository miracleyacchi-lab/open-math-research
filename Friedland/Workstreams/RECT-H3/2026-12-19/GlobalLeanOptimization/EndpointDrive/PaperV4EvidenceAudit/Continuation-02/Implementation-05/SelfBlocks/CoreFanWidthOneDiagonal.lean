import ElevenCoreWidthOneDiagonal

namespace RectangularH3.FortyEight.SmallWide
open RectangularH3.ElevenCore

/-- Original p-values of the width-one self blocks among the 76 cases.
For p=19 only the last height is used. -/
def coreFanWidthOneP (i : Fin 6) : ℕ :=
  if i.val=0 then 9 else if i.val=1 then 12 else if i.val=2 then 14 else
    if i.val=3 then 17 else if i.val=4 then 20 else 19

def coreFanWidthOneSeedY (i : Fin 6) (j : Fin 13) : ℕ :=
  elevenCoreSeedState ((coreFanWidthOneP i+1)*(j.val+1))%1009

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1500000 in
theorem coreFan_width_one_seedY_pos :
    ∀ (i : Fin 6) (j : Fin 13), 0<coreFanWidthOneSeedY i j := by
  decide

/-- Literal diagonal singularity equations on the quotient pullback for
each of the original width-one self-blocks. The original raw coordinate
Y already kills that pullback; no equation from a different block is used. -/
theorem coreFan_width_one_diag_literal
    (i : Fin 6) (H : ℕ) (hn : coreFanWidthOneP i-H≤13)
    (Z : Fin (coreFanWidthOneP i-H) → Fin (coreFanWidthOneP i) → ℂ)
    (h : ∀ j u, Z j u * (coreFanWidthOneSeedY i (Fin.castLE hn j):ℂ)=0) :
    Z=0 := by
  funext j u
  exact (mul_eq_zero.mp (h j u)).resolve_right (Nat.cast_ne_zero.mpr
    (Nat.ne_of_gt (coreFan_width_one_seedY_pos i (Fin.castLE hn j))))

#print axioms coreFan_width_one_diag_literal
end RectangularH3.FortyEight.SmallWide
