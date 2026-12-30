import FAV24ColoredProbeV122039
import FAV24OwnerRawPlanV152039

namespace RectangularH3.FA2039S
open RectangularH3
noncomputable section

namespace ColoredRouting2039
variable {a b r : ℕ} {D : OwnerSystem2039 a b r} (R : ColoredRouting2039 D)

/-- Each binary probe uses the already proved ordinary actual receiver
packing at its ONE recipient, not a separate full tensor witness.
The global colored chart is common by grid_of_probe_fills. -/
theorem grid_of_probe_packings (c : ℕ)
    (packs : ∀x,(R.probe x).ReceiverPacking c x) : GridSpan a b c r := by
  apply R.grid_of_probe_fills c
  intro x
  exact (packs x).chooseBalanced.toPaid.toSeatPlan.toPhysical.receiverFilled

end ColoredRouting2039

namespace RawOwnerPlan2039
variable {a b r : ℕ} (P : RawOwnerPlan2039 a b r)

/-- The actual binary-probe raw record changes ONLY the original
recipient indicators. The original owner and packet cardinal equality
proof fields, hence the actual chosen physical label equivalences,
remain the same. -/
def probePlan (R : ColoredRouting2039 P.system) (x : Fin a) : RawOwnerPlan2039 a b r :=
  { P with
    sendA := (R.probe x).sendA
    sendB := (R.probe x).sendB
    awayA := (R.probe x).awayA
    awayB := (R.probe x).awayB
    bits := (R.probe x).bits }

theorem probePlan_system (R : ColoredRouting2039 P.system) (x : Fin a) :
    (P.probePlan R x).system=R.probe x := rfl

/-- The original arbitrary-color ordinary packet construction consumes
only one real per-recipient raw gate of each probe. In particular an
actual 3-color packet need not be divided into fake physical groups. -/
theorem grid_of_raw_probe_receivers (R : ColoredRouting2039 P.system) (c : ℕ)
    (ok : ∀x,(P.probePlan R x).RawReceiverGate c x) : GridSpan a b c r := by
  apply R.grid_of_probe_packings c
  intro x
  change (P.probePlan R x).system.ReceiverPacking c x
  exact (P.probePlan R x).packing (ok x)

end RawOwnerPlan2039
#print axioms ColoredRouting2039.grid_of_probe_packings
#print axioms RawOwnerPlan2039.probePlan_system
#print axioms RawOwnerPlan2039.grid_of_raw_probe_receivers
end
end RectangularH3.FA2039S
