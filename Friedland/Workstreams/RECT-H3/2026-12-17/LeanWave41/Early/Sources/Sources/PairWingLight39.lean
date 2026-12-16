import PairWingCells39
import Early30Registry

/-! Do not import the unrelated two-sided middle endpoint proof. Each
question in the exact finite early list has its own explicit grid proof. -/
namespace RectangularH3.Middle29.Early

theorem all_early_paired39 : AllEarly := by
  intro a b c w hs he
  exact (point_or_list w hs he (fun {_} hz => complete_registry w.1 w.2.1 hz)).elim
    id (all_remaining_paired39 a b c)

theorem first_band39 {a b c : ℕ} (w : Wing a b) (hs : Strict a b c)
    (hc : c ≤ L a b + 4) : GridSpan a b c (expected a b c) :=
  all_early_paired39 a b c w hs hc

#print axioms all_early_paired39
#print axioms first_band39
end RectangularH3.Middle29.Early
