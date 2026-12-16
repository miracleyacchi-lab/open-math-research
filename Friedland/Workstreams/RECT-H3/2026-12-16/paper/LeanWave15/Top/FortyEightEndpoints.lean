import FortyEightBudget

/-!
For long thick inputs no artificial cap is needed. The true endpoint
rL/E is inside the strict domain and the entire rank interval is recovered
by projection. Thus geometry may work at maximal representatives only.
-/
namespace RectangularH3.FortyEight
open Boundary Boundary.Matching
variable {a b c : ℕ}

structure Endpoint (a b c : ℕ) : Prop where
  strict : Strict a b c
  long : L a b + 5 ≤ c
  thick : 3*b < deficit a b c
  top : c = expected a b c * L a b / deficit a b c
  sigma : expected a b c * L a b < deficit a b c * c + deficit a b c
  first : 7 ≤ a
  height : 3*(L a b+c) < a*L a b
  unmatched : ¬ Covers a b c
  budget : Budget a b c (deficit a b c / L a b) (deficit a b c % L a b) (expected a b c % c)

/-- Upper equality is not used. The endpoint is *strictly* below r,
and r is at most the excluded upper dimension when E>3b. -/
theorem true_top (hs : Strict a b c) (hl : L a b + 5 ≤ c)
    (ht : 3*b < deficit a b c) :
    let d := expected a b c * L a b / deficit a b c
    c ≤ d ∧ d < expected a b c ∧ Strict a b d ∧ expected a b d = expected a b c := by
  let r := expected a b c
  let E := deficit a b c
  let d := r*L a b/E
  have ha := hs.first
  have hb := hs.ordered₁
  have hL : 0 < L a b := by unfold L; omega
  have hEq : E+r = a*b := Nat.sub_add_cancel (expected_pos_lt_product hs).2.le
  have hsplit := product_split ha hb
  have hEL : L a b < E := by dsimp [E]; unfold L; omega
  have hE : 0 < E := by omega
  have hr : 0 < r ∧ r < a*b := expected_pos_lt_product hs
  have hd : d < r :=
    (Nat.div_lt_iff_lt_mul hE).mpr (Nat.mul_lt_mul_of_pos_left hEL hr.1)
  have hU : r ≤ Upper a b := by omega
  have hcd : c ≤ d := (Nat.le_div_iff_mul_le hE).mpr (by
    rw [Nat.mul_comm]
    exact (rank_bounds hs (by omega)).2.1)
  have hsd : Strict a b d := ⟨ha,hb,hs.ordered₂.trans_le hcd,hd.trans_le hU⟩
  refine ⟨hcd,hd,hsd,?_⟩
  change expected a b d = r
  apply (critical_plateau (by omega) hr.1 hr.2.le (by omega : 0 < L a b+d)).mpr
  constructor
  · have lo := ((critical_plateau (by omega) hr.1 hr.2.le
      (by omega : 0 < L a b+c)).mp (rfl : expected a b c = r)).1
    exact lo.trans_le (Nat.mul_le_mul_left _ hcd)
  · rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hE).mp (le_refl d)

/-- Transfer an actual spanning witness at the top back to c. The
matching dispatcher is run at the endpoint, not presumed monotone. -/
theorem from_endpoint (hs : Strict a b c) (hl : L a b + 5 ≤ c)
    (ht : 3*b < deficit a b c)
    (finish : ∀ d, Endpoint a b d → SpanAt a b d) : GridSpan a b c (expected a b c) := by
  let d := expected a b c * L a b / deficit a b c
  obtain ⟨hcd,_,hsd,hr⟩ := true_top hs hl ht
  change c ≤ d at hcd
  change Strict a b d at hsd
  change expected a b d = expected a b c at hr
  apply grid_on_smaller_critical_plateau hcd hr.symm
  by_cases hm : Covers a b d
  · exact complex_of_grid (grid_of_cover hsd hm)
  have he : deficit a b d = deficit a b c := by unfold deficit; rw [hr]
  have ht' : 3*b < deficit a b d := he.symm ▸ ht
  have htop : d = expected a b d * L a b / deficit a b d := by rw [hr,he]
  have hsig : expected a b d * L a b < deficit a b d * d + deficit a b d := by
    rw [← Nat.mul_succ,Nat.mul_comm (deficit a b d)]
    apply (Nat.div_lt_iff_lt_mul (show 0 < deficit a b d by omega)).mp
    exact htop.symm.trans_lt (Nat.lt_succ_self d)
  have hld : L a b < d := by omega
  obtain ⟨h7,hw,_⟩ := thick_bounds hsd hld ht'
  exact finish d ⟨hsd,hl.trans hcd,ht',htop,hsig,h7,hw,hm,budget_of_unmatched hsd hld ht' hm⟩

/-- The finite FORTYEIGHT entry window is specifically the range outside
the preceding a≥65 and b≥400a theorems. These arithmetic consequences
do not assert that those preceding theorems are formalized. -/
theorem finite_window (he : Endpoint a b c) (ha : a ≤ 64) (hb : b < 400*a) :
    b ≤ 25599 ∧ c ≤ 521773 ∧ 1 ≤ deficit a b c / L a b ∧ deficit a b c / L a b ≤ 31 := by
  have hL : L a b ≤ 25661 := by unfold L; omega
  have hM : a * L a b ≤ 64 * L a b := Nat.mul_le_mul_right _ ha
  have hh := he.height
  have h := he.budget.layerTop
  have hp := he.budget.layerPos
  omega

#print axioms true_top
#print axioms from_endpoint
#print axioms finite_window
end RectangularH3.FortyEight
