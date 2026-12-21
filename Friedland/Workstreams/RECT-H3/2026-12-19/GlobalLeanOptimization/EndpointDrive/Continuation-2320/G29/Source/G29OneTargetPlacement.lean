import G29OneTargetRosterUse

namespace RectangularH3.G29OneTarget

def packageFillOK (g : Nat) : Bool :=
  let proposed := filler g
  let res := reserved g
  (List.range (ell g)).all fun v =>
    decide ((((res.filter fun z => z.coordinate == v).map Reserved.cost).sum +
      (proposed.filter fun z => z.1 == v).length) = K g)

/-- This checker is on finite labels and integer sizes only; it neither
computes nor presumes full-spark, rank, or any physical matrix equality. -/
def placementChecked (g : Nat) : Bool := placementOK g && packageFillOK g

theorem filled_coordinate_budget (g v : Nat) (hv : v<ell g)
    (h : placementChecked g = true) :
    (((reserved g).filter fun z => z.coordinate == v).map Reserved.cost).sum +
      ((filler g).filter fun z => z.1 == v).length = K g := by
  have c := (Bool.and_eq_true_iff.mp h).2
  exact of_decide_eq_true (List.all_eq_true.mp c v (List.mem_range.mpr hv))

#print axioms filled_coordinate_budget
end RectangularH3.G29OneTarget
