import FAV24ScalarColorTableV22039
import FAV24ScalarPacketTableBridgeV162039
import FAV24ColoredReceiverProbeV162039

open scoped BigOperators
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
  let E := Row.rawProbe T F x
  let maxArm := F.maxArm[x.val]!
  let gate (t:Fin F.a) : Prop :=
    E.M x+E.M t≤F.c ∧
    (∀i,E.K x≤E.M i) ∧
    (∀h:E.Active x,E.groupSize h.val≤F.c-(E.M x+E.M t)) ∧
    (∀h:E.Active x,∀u,E.arms x h.val u≤maxArm) ∧
    ((∑h:E.Active x,∑u,(1+E.arms x h.val u))+
      (F.c-(E.M x+E.M t)-1)*maxArm≤E.K x*(F.c-(E.M x+E.M t))) ∧
    (E.K x*(F.c-(E.M x+E.M t))≤F.r-E.M x-E.M t+
      ∑h:E.Active x,∑u,E.arms x h.val u)
  have hs : gate (prev x) := ok.2.2.2.2.2.2.2 x
  have hr : gate (Q.prev x) := (congrArg gate hprev).symm ▸ hs
  obtain ⟨fixed,sizes,fit,cap,paid,enough⟩ := hr
  exact ⟨fixed,sizes,fit,maxArm,cap,paid,enough⟩
#print axioms grid_of_color_row
end
end RectangularH3.FA2039S.ScalarPacketTable2039.ColorTable
