import ShortSeedElimination

namespace RectangularH3.ShortPerfect
open ShortPlateau Boundary.Matching SubmissionWave14

/-- Exact surplus, including nonperfect matched seeds. -/
def excess (a b u : ℕ) : ℤ :=
  ((a+b+(b+u)-2:ℕ):ℤ)*expected a b (b+u) - (a:ℤ)*b*(b+u)

theorem plateau_iff {a b u : ℕ} (hg : u+2<a) (hb : a≤b) (k : ℕ) :
    expected a (b+2*k) (b+2*k+u)=expected a b (b+u)+a*k ↔
      excess a b u + k*cut a b u < width a b u := by
  let R := expected a b (b+u)
  have hp := critical_pos a b u hg hb
  have hc : slope a (b+2*k) u (R+a*k-1)=cut a b u := by
    have h := offset_shift a u b R k
    change 0 < R at hp
    unfold cut
    change _ = slope a b u R - 4
    unfold slope at *
    omega
  have he : expected a (b+2*k) (b+2*k+u)=expected a b (b+u)+a*k ↔
      ¬ expected a (b+2*k) (b+2*k+u)≤R+a*k-1 := by
    have := rank_step_iter (e:=b) hg k
    dsimp [R]
    omega
  rw [he,expected_le_iff _ _ _ _ hg, hc, width_tick,not_le]
  have hF : width a b u * (cut a b u+4) - weight a u = 4*excess a b u := by
    unfold cut
    rw [sub_add_cancel]
    exact factorization a b u _ hg
  constructor <;> intro h <;> linarith only [h,hF]

/-- A whole critical interval from either exact sliced construction
at one actual width. All conditions are now arithmetic. -/
theorem interval {a b u : ℕ} (ha : 4≤a) (hb : a≤b) (hu : 0<u) (hg : u+2<a)
    (h : Covers a b (b+u) ∨ SlicedZero a b (b+u)) (k : ℕ)
    (he : excess a b u + k*cut a b u < width a b u) :
    GridSpan a (b+2*k) (b+2*k+u) (expected a (b+2*k) (b+2*k+u)) :=
  match_ray ha hu hg ⟨b,k,hb,rfl,h,(plateau_iff hg hb k).mpr he⟩

#print axioms plateau_iff
#print axioms interval
end RectangularH3.ShortPerfect
