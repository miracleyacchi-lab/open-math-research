import ClaudeP3Pay
import PivotAAKeys
import FamilyAA58
import TriAAStar
open RectangularH3 RectangularH3.Backwards107
namespace RectangularH3.SmallW.Raw.ClaudeP3
open Layout ApplyZ MediumAA StarP3
set_option Elab.async false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
variable {b c d:ℕ}

/-- V24 §7.54 and appendix P.3, first group, a=5, b<98 included:
after the (8,18) pivot (`Pivot.all`), `fam58`, `verifiedStarAA` and the
corrected tests of `ClaudeP3Pay`, only the eight pairs of `left8` remain. -/
theorem reduce8 (st:Strict 5 b c) (eq:deficit 5 b c=L 5 b+d)
    (hd:15≤d) (lo:b<6*d) (hi:5*d≤4*b+8):
    GridSpan 5 b c (expected 5 b c) ∨ (b,d)∈left8:=by
  rcases Pivot.reduce16 Pivot.all verifiedStarAA fam58 st eq hd lo hi with g|m
  · exact .inl g
  by_cases pay:paid b d=true
  · exact .inl (usePaid st eq hd pay)
  exact .inr (List.mem_filter.mpr ⟨m,by simp [pay]⟩)

/-- Third sides with a given deficit, below the strict upper end `4*b`. -/
def cands (b E:ℕ) : List ℕ := (List.range (4*b)).filter (fun c=> decide (b<c ∧ deficit 5 b c=E))

theorem mem_cands (st:Strict 5 b c) : c∈cands b (deficit 5 b c):=by
  have hu:=st.upper
  have hc:=st.ordered₂
  unfold Upper at hu
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true ⟨hc,rfl⟩⟩

/-- The thirteen formats (5,b,c) behind the eight pairs. -/
def points13 : List (ℕ×ℕ) :=
  [(18,29),(18,30),(19,34),(20,35),(21,37),(22,39),(22,40),(23,41),(25,45),(25,46),
   (38,96),(38,97),(38,98)]

theorem cands8 :
    cands 18 37=[29,30] ∧ cands 19 37=[34] ∧ cands 20 39=[35] ∧ cands 21 41=[37] ∧
    cands 22 42=[39,40] ∧ cands 23 44=[41] ∧ cands 25 47=[45,46] ∧ cands 38 56=[96,97,98]:=by
  decide +kernel

theorem points_of_left8 (h:(b,d)∈left8) (st:Strict 5 b c) (eq:deficit 5 b c=L 5 b+d) :
    (b,c)∈points13:=by
  have m:=mem_cands st
  rw [eq] at m
  rw [left8_eq] at h
  obtain ⟨c1,c2,c3,c4,c5,c6,c7,c8⟩:=cands8
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [show L 5 18+16=37 by decide,c1] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> decide
  · rw [show L 5 19+15=37 by decide,c2] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    subst m; decide
  · rw [show L 5 20+16=39 by decide,c3] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    subst m; decide
  · rw [show L 5 21+17=41 by decide,c4] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    subst m; decide
  · rw [show L 5 22+17=42 by decide,c5] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> decide
  · rw [show L 5 23+18=44 by decide,c6] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    subst m; decide
  · rw [show L 5 25+19=47 by decide,c7] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> decide
  · rw [show L 5 38+15=56 by decide,c8] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl <;> decide

/-- First group of P.3 at a=5 (with §7.54 for b≥98): every format is a grid
except the thirteen explicit formats of `points13`. -/
theorem reduce13 (st:Strict 5 b c) (eq:deficit 5 b c=L 5 b+d)
    (hd:15≤d) (lo:b<6*d) (hi:5*d≤4*b+8):
    GridSpan 5 b c (expected 5 b c) ∨ (b,c)∈points13:=by
  rcases reduce8 st eq hd lo hi with g|m
  · exact .inl g
  exact .inr (points_of_left8 m st eq)

#print axioms reduce8
#print axioms cands8
#print axioms points_of_left8
#print axioms reduce13
/-- The top third side of each rank interval, as required by the guard
`ScopeRankTopGuard0711` of `RootPortSecond198`. -/
def tops8 : List (ℕ×ℕ) :=
  [(18,30),(19,34),(20,35),(21,37),(22,40),(23,41),(25,46),(38,98)]

theorem top_of_points (h:(b,c)∈points13)
    (top:c=Backwards107.smallRankHigh0225 5 b (expected 5 b c)) : (b,c)∈tops8:=by
  simp only [points13,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    first | decide | (exfalso; revert top; decide)

/-- With the rank-top guard: only the eight formats of `tops8` remain. -/
theorem reduceTop (st:Strict 5 b c) (eq:deficit 5 b c=L 5 b+d)
    (hd:15≤d) (lo:b<6*d) (hi:5*d≤4*b+8)
    (top:c=Backwards107.smallRankHigh0225 5 b (expected 5 b c)):
    GridSpan 5 b c (expected 5 b c) ∨ (b,c)∈tops8:=by
  rcases reduce13 st eq hd lo hi with g|m
  · exact .inl g
  exact .inr (top_of_points m top)

#print axioms top_of_points
#print axioms reduceTop
end RectangularH3.SmallW.Raw.ClaudeP3
