import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
namespace RectangularH3.Gale
open Set
/-- The bad test is imposed at the same parameter and direction, and
all equations have to hold together. No rule that two nonempty open
sets must intersect is used. -/
theorem u2_the_good_locus_of_the_all_directions_receiver_test_is_actually_open_on_a_true_physical_continuous_chart_when_failure_is_jointly_closed_on_the_same_compact_direction_space_dec26
    {P X:Type*}[TopologicalSpace P][TopologicalSpace X][CompactSpace X]
    (bad:Set (P×X))(closed:IsClosed bad):
    IsOpen {p:P|∀x:X,(p,x)∉bad}:=by
  classical
  have h:=isClosedMap_fst_of_compactSpace (Y:=X) bad closed
  have e:{p:P|∀x:X,(p,x)∉bad}=(Prod.fst '' bad)ᶜ:=by
    ext p
    constructor
    · intro no hit
      obtain ⟨⟨a,x⟩,hh,rfl⟩:=hit
      exact no x hh
    · intro no x hit
      exact no ⟨(p,x),hit,rfl⟩
  rw [e]
  exact h.isOpen_compl
end RectangularH3.Gale
