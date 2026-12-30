import FAV24ScalarColorTableV22039
import FAV24ScalarPacketTableBridgeV112039
import FAV24ColoredReceiverProbeV112039

namespace RectangularH3.FA2039S.ScalarPacketTable2039.ColorTable
noncomputable section

/-- Exact raw arithmetic consumer for the whole original arbitrary-color
ordinary packet construction. The one common physical chart and each
binary probe's real receiver packing are constructed by the proved
bridges above, not supplied by finite table rows. -/
theorem grid_of_color_row (T : Array Donor) (F : ScalarPacketTable2039.Row)
    (ok : Row.valid T F) : GridSpan F.a F.b F.c F.r := by
  let D := Row.rawBase T F
  have own : D.ownerOK := ok.2.2.2.2.2.2.1
  let P := D.toRaw.toPlan (D.toRawOwner own)
  let R : ColoredRouting2039 P.system := {
    color := Row.color T F
    away := Row.colorAway T F ok
    alternate := alternate
    alternateAway := alternateAway2039 ok.1
  }
  apply P.grid_of_raw_probe_receivers R F.c
  intro x
  let Q := P.probePlan R x
  have hprev : Q.prev x=prev x :=
    (prev_reverse (by have h:=Q.aBound;omega) x).symm
  obtain ⟨fixed,sizes,fit,cap,paid,enough⟩ := ok.2.2.2.2.2.2.2 x
  refine {
    fixedBound:=by rw [hprev];exact fixed
    sizes:=sizes
    fit:=?_
    maxArm:=F.maxArm[x.val]!
    weightCap:=cap
    paid:=?_
    enough:=?_
  }
  · intro h
    change Q.groupSize h.val≤Q.ell F.c x
    rw [RawOwnerPlan2039.ell,hprev]
    exact fit h
  · change (∑h:Q.Active x,∑u,(1+Q.rawArms x h.val u))+
        (Q.ell F.c x-1)*F.maxArm[x.val]!≤Q.K x*Q.ell F.c x
    rw [RawOwnerPlan2039.ell,hprev]
    exact paid
  · change Q.K x*Q.ell F.c x≤F.r-Q.M x-Q.M (Q.prev x)+
        ∑h:Q.Active x,∑u,Q.rawArms x h.val u
    rw [RawOwnerPlan2039.ell,hprev]
    exact enough
#print axioms grid_of_color_row
end
end RectangularH3.FA2039S.ScalarPacketTable2039.ColorTable
