import U1GenuineSeparatedStocksDec26
namespace RectangularH3.Backwards107.YearEnd.OriginalJ81Rank173OnTheRealVariablePrefixesDec28
open RectangularH3.Backwards107.U1AllOwner.HeteroWhole.Flow
open scoped BigOperators
set_option maxHeartbeats 2000000
/-- An actual single destination for each individual (donor,grade), shared by all receiver tests. -/
private def recipient (h: Fin 17)(j:ℕ) : ℕ :=
  if j=3 ∨ j=4 then h.val+1
  else if (j=1 ∨ j=2) ∧ h.val<15 then 18+h.val/3 else 0
private def width (l:Fin 22)(h:Fin 17) : ℕ :=
  if l.val=h.val then 5 else if h.val<15 ∧ l.val=17+h.val/3 then 3 else 0
def physical : NativeEdgeBank 22 17 4 where
  limit := width
  items := fun l h => (Finset.range (width l h)).filter (fun j => recipient h j=l.val+1)
  inc := by intro l h; unfold width; split <;> first | decide | (split <;> decide)
  inside := by intro l h;exact Finset.filter_subset _ _
  distinct := by
    intro h l v ne
    apply Finset.disjoint_left.mpr
    intro j hj hv
    have p := (Finset.mem_filter.mp hj).2
    have q := (Finset.mem_filter.mp hv).2
    exact ne (Fin.ext (by omega))
/-- Each of the first seventeen receivers gets 3+4, the five remaining ones each get 3 copies of 1+2.
The former use a single prefix of width 5, the latter use three true prefixes of width 3. -/
theorem the_real_mixed_five_and_three_grade_prefix_bank_pays_the_critical_original_j81_grid_173 :
    GridSpan 17 19 39 173 := by
  apply arbitrary_separated_original_owner_stocks_and_native_grade_payments_give_the_true_grid
    (n:=4) physical
  all_goals decide
end RectangularH3.Backwards107.YearEnd.OriginalJ81Rank173OnTheRealVariablePrefixesDec28
