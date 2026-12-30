import ClaudeP3Join
open RectangularH3 RectangularH3.Backwards107
namespace RectangularH3.SmallW.Raw.ClaudeP3
set_option Elab.async false
set_option maxHeartbeats 4000000
variable {b c d:ℕ}

/-- Critical ranks of the eight remaining formats. -/
theorem tops8_r : expected 5 18 30=53 ∧ expected 5 19 34=58 ∧ expected 5 20 35=61 ∧
    expected 5 21 37=64 ∧ expected 5 22 40=68 ∧ expected 5 23 41=71 ∧
    expected 5 25 46=78 ∧ expected 5 38 98=134:=by decide

/-- The open obligation of this block, stated with explicit ranks. -/
def Tops8Goal : Prop :=
  GridSpan 5 18 30 53 ∧ GridSpan 5 19 34 58 ∧ GridSpan 5 20 35 61 ∧ GridSpan 5 21 37 64 ∧
  GridSpan 5 22 40 68 ∧ GridSpan 5 23 41 71 ∧ GridSpan 5 25 46 78 ∧ GridSpan 5 38 98 134

/-- Once the eight explicit grids are given, the whole block
(15≤d, b<6d, 5d≤4b+8, rank-top c) is closed. -/
theorem closeTop (h:Tops8Goal) (st:Strict 5 b c) (eq:deficit 5 b c=L 5 b+d)
    (hd:15≤d) (lo:b<6*d) (hi:5*d≤4*b+8)
    (top:c=smallRankHigh0225 5 b (expected 5 b c)) : GridSpan 5 b c (expected 5 b c):=by
  rcases reduceTop st eq hd lo hi top with g|m
  · exact g
  obtain ⟨r1,r2,r3,r4,r5,r6,r7,r8⟩:=tops8_r
  obtain ⟨g1,g2,g3,g4,g5,g6,g7,g8⟩:=h
  simp only [tops8,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
  rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [r1];exact g1
  · rw [r2];exact g2
  · rw [r3];exact g3
  · rw [r4];exact g4
  · rw [r5];exact g5
  · rw [r6];exact g6
  · rw [r7];exact g7
  · rw [r8];exact g8

#print axioms tops8_r
#print axioms closeTop
end RectangularH3.SmallW.Raw.ClaudeP3
