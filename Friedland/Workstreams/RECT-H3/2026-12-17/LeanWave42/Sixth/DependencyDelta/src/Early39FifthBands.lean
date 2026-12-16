import PlateauEndpoint
import Early38SplitBoard
import Early39Limit

/-!
Unconditional endpoint and complete fifth-excess plateaus for
the short-width cells not covered by the previous BinaryScope
files. Every lift is coordinate projection at the same rank.
-/
namespace RectangularH3.AxisGraph.Many
open Middle38.SplitPrice
variable {a b c R C : ℕ}

private theorem fifth_project (H : Strict a b c) (hE : deficit a b c=L a b+5)
    (he : a*b=R+(L a b+5)) (hk : R*L a b<(L a b+5)*(C+1))
    (h : GridSpan a b C R) :
    GridSpan a b c (expected a b c) := by
  have hR : expected a b c=R := by unfold deficit at hE;omega
  have hc := (budget H (by decide : 0<5) hE).2
  rw [hR] at hc ⊢
  have hle : c≤ C := by
    by_contra! hn
    exact (not_lt_of_ge hc) (hk.trans_le (Nat.mul_le_mul_left _ hn))
  exact grid_of_complex (span_project_last hle (complex_of_grid h))

theorem fifth_5_10 (H : Strict 5 10 c) (hE : deficit 5 10 c=L 5 10+5) :
    GridSpan 5 10 c (expected 5 10 c) := by
  apply painted_grid H hE (by decide : 2≤2) (by decide) (by decide) (by decide)
  decide

theorem fifth_5_11 (H : Strict 5 11 c) (hE : deficit 5 11 c=L 5 11+5) :
    GridSpan 5 11 c (expected 5 11 c) := by
  apply fifth_project (C:=26) (R:=36) H hE (by decide) (by decide)
  exact covered (l:=[⟨13,18,2,[⟨4,1,1,7,13,1⟩,⟨4,1,1,3,14,1⟩,⟨3,1,1,8,9,1⟩]⟩])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem fifth_6_10 (H : Strict 6 10 c) (hE : deficit 6 10 c=L 6 10+5) :
    GridSpan 6 10 c (expected 6 10 c) := by
  apply fifth_project (C:=30) (R:=41) H hE (by decide) (by decide)
  exact covered (l:=[⟨11,15,2,[⟨4,1,1,7,16,1⟩,⟨3,1,1,8,11,1⟩]⟩,
      ⟨8,11,1,[⟨4,1,1,5,16,1⟩,⟨3,1,1,6,11,1⟩]⟩])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem fifth_7_9 (H : Strict 7 9 c) (hE : deficit 7 9 c=L 7 9+5) :
    GridSpan 7 9 c (expected 7 9 c) := by
  apply fifth_project (C:=32) (R:=44) H hE (by decide) (by decide)
  exact covered (l:=[⟨8,11,4,[⟨5,1,1,5,25,1⟩,⟨4,1,1,6,19,1⟩]⟩])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms fifth_5_10
#print axioms fifth_5_11
#print axioms fifth_6_10
#print axioms fifth_7_9
end RectangularH3.AxisGraph.Many
