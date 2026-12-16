import SecondThrough
import GF5ShardF42566Grid
import GF5ShardF42772Grid

/-! Unconditional dispatcher for the strict second-normal plateau and
all smaller deficiencies, with separately checked GF(5) literals. -/
namespace RectangularH3.Four
variable {a b c : ℕ}

theorem strict_second (h : Strict a b c) (hd : deficit a b c = L a b + 2) :
    GridSpan a b c (expected a b c) :=
  strict_second_of_two Packed5.GF5ShardF42566.exact_grid Packed5.GF5ShardF42772.exact_grid h hd

theorem strict_through_second (h : Strict a b c) (hd : deficit a b c ≤ L a b + 2) :
    GridSpan a b c (expected a b c) :=
  strict_through_second_of_two Packed5.GF5ShardF42566.exact_grid Packed5.GF5ShardF42772.exact_grid h hd

theorem inclusive_through_second (h : Inclusive a b c) (hd : deficit a b c ≤ L a b + 2) :
    GridSpan a b c (expected a b c) :=
  inclusive_through_second_of_two Packed5.GF5ShardF42566.exact_grid Packed5.GF5ShardF42772.exact_grid h hd

theorem exact_iff_above_second :
    H3Exact ↔ ∀ a b c, Strict a b c → L a b + 2 < deficit a b c →
      GridSpan a b c (expected a b c) :=
  exact_iff_above_second_of_two Packed5.GF5ShardF42566.exact_grid Packed5.GF5ShardF42772.exact_grid

#print axioms strict_second
#print axioms strict_through_second
#print axioms inclusive_through_second
#print axioms exact_iff_above_second
end RectangularH3.Four
