import ThirdSegmentGrid107
import ThirdSegments107

namespace RectangularH3.EarlyTransport46.ThirdSegment107

/-- Adjacent subintervals suffice. This induction is on the short list of
rows, not on the number of widths or the number of possible masks. -/
theorem grid_of_tiles {a p l u m : ℕ} {ds : List Row}
    (ht : tiles a p l u ds = true) (hl : l≤m) (hu : m≤u) :
    let b := 2*m-p
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  induction ds generalizing l with
  | nil =>
    simp only [tiles,beq_iff_eq] at ht
    omega
  | cons d ds ih =>
    simp only [tiles,Bool.and_eq_true,decide_eq_true_eq] at ht
    obtain ⟨⟨rfl,rfl,rfl,_,hd⟩,ht⟩ := ht
    by_cases h : m≤d.u
    · exact grid d hd hl h
    · exact ih ht (by omega)

/-- Every width in each of the 106 arithmetic progressions. -/
theorem grid_of_run {g : Run} (hg : g∈runs) {m : ℕ} (hl : g.l≤m) (hu : m≤g.u) :
    let b := 2*m-g.p
    GridSpan g.a b (g.a+b+1) (expected g.a b (g.a+b+1)) := by
  have h := List.all_eq_true.mp runs_checked g hg
  exact grid_of_tiles (ds:=g.rows) h hl hu

def hit (a b : ℕ) (g : Run) : Bool :=
  decide (g.a=a ∧ g.p=b%2 ∧ g.l≤(b+1)/2 ∧ (b+1)/2≤g.u)

def covers (a b : ℕ) : Bool := runs.any (hit a b)

/-- Public test on the two original dimensions; no hypothesis about the
critical rank, mask, receiver quotas, or geometry. -/
theorem catalog_grid {a b : ℕ} (h : covers a b=true) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  obtain ⟨g,hg,ht⟩ := List.any_eq_true.mp h
  obtain ⟨ha,hp,hl,hu⟩ := of_decide_eq_true ht
  have hh := grid_of_run hg hl hu
  have hb : 2*((b+1)/2)-g.p=b := by omega
  dsimp only at hh
  rwa [hb,ha] at hh

#print axioms grid_of_run
#print axioms catalog_grid
end RectangularH3.EarlyTransport46.ThirdSegment107
